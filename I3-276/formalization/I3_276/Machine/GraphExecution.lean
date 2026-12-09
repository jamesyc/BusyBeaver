module
public import I3_276.Machine.RegisterGraph
public import Turing.Machine.Tape.SymbolicWords
public import Turing.RegisterMachine.Basic
@[expose] public section

open I3_276.Shared

open Turing

namespace I3_276.VM
open Turing.Machine.Packed
open Turing.Machine.Tape.WordConfig (decode)
open Turing.Machine.Tape (packAfter packAfter_zero packAfter_append packAfter_marks packAfter_bits ones_add)

private theorem file_eq (rs ts : Registers) (v w : Nat → Nat)
    (ok : ∀ i, i < 11 → ∀ tail, packAfter v (rs i) tail = packAfter w (ts i) tail)
    (is : List Nat) (bound : ∀ i ∈ is, i < 11) (last : Nat) :
    packAfter v (is.flatMap fun i => [.bit false,.bit true] ++ rs i) last =
    packAfter w (is.flatMap fun i => [.bit false,.bit true] ++ ts i) last := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [List.flatMap_cons, packAfter_append]
    simp only [packAfter, Bool.toNat_false, Bool.toNat_true]
    rw [ih (fun j hj => bound j (List.mem_cons_of_mem _ hj)),
      ok i (bound i (List.mem_cons_self ..))]

/-- Two displays at the same address coincide whenever the total mark counts
in the gap and in each of the eleven register slots coincide. -/
theorem frame_eq (pc) (p k) (rs ts) (v w : Nat → Nat)
    (gap : p - String.length pc + v 11 = k - String.length pc + w 11)
    (regs : ∀ i, i < 11 → ∀ tail, packAfter v (rs i) tail = packAfter w (ts i) tail) :
    decode (frame pc p rs) v = decode (frame pc k ts) w := by
  have eqfile := file_eq rs ts v w regs (List.range 11).reverse
    (by simp) 0
  simp only [frame, Turing.Machine.Tape.WordConfig.decode, facing, ↓reduceIte, Configuration.mk.injEq, true_and,
    ← packAfter_zero, packAfter_append, packAfter_marks, packAfter, ← ones_add]
  simp only [bitsOf, packAfter_bits _ (· == '1') v w, gap, eqfile, List.reduceReplicate, packAfter,
    Bool.toNat_false, Nat.add_zero, Nat.mul_zero, and_self]

structure CounterState where
  pc : String
  regs : Nat → Nat
  extra : Nat

def CounterState.values (s : CounterState) (i : Nat) : Nat :=
  if i = 11 then s.extra else s.regs i

def CounterState.config (s : CounterState) : Configuration :=
  decode (frame s.pc 64 variables) s.values

def CounterState.update (s : CounterState) (dst : String) (r n : Nat) : CounterState :=
  ⟨dst, Turing.RegisterMachine.write s.regs r n, s.extra+1⟩

def PositiveReach (a b : Configuration) : Prop := ∃ n, 0 < n ∧ run machine n a = some b

private theorem first_bit (pc : String) (rs : Registers) :
    ∃ b xs, (frame pc 64 rs).front = .bit b :: xs := by
  unfold frame bitsOf
  cases h : pc.toList with
  | nil =>
    have empty : pc = "" := by
      apply String.toList_inj.mp
      exact h
    subst pc
    exact ⟨true,_,rfl⟩
  | cons a xs => exact ⟨_,_,rfl⟩

theorem positive_edge {pc rs dst} (h : FirstTrace (frame pc 64 rs) dst)
    (v : Nat → Nat) : PositiveReach (decode (frame pc 64 rs) v) (decode dst v) := by
  let c := frame pc 64 rs
  obtain ⟨b,xs,hfront⟩ := first_bit pc rs
  have valid : c.q < machine.workingStates := by change 78 < 276; decide
  let t := moveBit c.q c.right c.rear b xs
  have first : symStep c = some t := by
    change c.front = .bit b :: xs at hfront
    simp [symStep, Turing.Machine.Tape.symStep, hfront, valid, t]
  have physical : step machine (decode c v) = some (decode t v) := by
    simpa only [Turing.Machine.Tape.WordConfig.decode, show c.front = .bit b :: xs from hfront, pack] using
      moveBit_sound valid c.right c.rear b xs v
  obtain ⟨u,stepTo,path⟩ := h
  have same : t = u := Option.some.inj (first.symm.trans stepTo)
  subst u
  obtain ⟨n,hn⟩ := Trace.realizes path v
  exact ⟨n+1,Nat.zero_lt_succ _,by rw [run,physical]; exact hn⟩

private theorem inc_target (s : CounterState) (r : Nat) (hr : r < 11)
    (dst : String) (len : dst.length ≤ 64) :
    decode (frame dst 65 (assign variables r [.bit true,.rep r])) s.values =
      (s.update dst r (s.regs r+1)).config := by
  apply frame_eq
  · simp [CounterState.values, CounterState.update]
    omega
  · intro i bound tail
    have hv : i ≠ 11 := by omega
    by_cases eq : i = r <;> simp [assign, variables, packAfter, CounterState.values,
      CounterState.update, Turing.RegisterMachine.write, hv, eq, ones, show r ≠ 11 from by omega]

private theorem zero_frame (s : CounterState) (r : Nat) (hr : r < 11)
    (zero : s.regs r = 0) (pc : String) :
    decode (frame pc 64 (assign variables r [])) s.values =
    decode (frame pc 64 variables) s.values := by
  apply frame_eq _ _ _ _ _ _ _ rfl
  intro i _ tail
  by_cases eq : i = r <;> simp [assign, variables, packAfter, CounterState.values,
    eq, show r ≠ 11 from by omega, zero, ones]

private def residual (s : CounterState) (r : Nat) : Nat → Nat :=
  fun i => if i = r then s.regs r - 1 else s.values i

private theorem dec_source (s : CounterState) (r : Nat) (hr : r < 11)
    (pos : s.regs r ≠ 0) :
    decode (frame s.pc 64 (assign variables r [.bit true,.rep r])) (residual s r) = s.config := by
  apply frame_eq
  · simp [residual, show 11 ≠ r from by omega]
  · intro i bound tail
    by_cases eq : i = r
    · subst i
      simp only [assign, variables, packAfter, residual, Bool.toNat_true,
        CounterState.values, show ¬r = 11 from by omega, ↓reduceIte]
      rw [show s.regs r = (s.regs r-1)+1 from by omega] at ⊢
      simp [ones]
    · simp [assign, variables, packAfter, residual, eq]

private theorem dec_target (s : CounterState) (r : Nat) (hr : r < 11)
    (dst : String) (len : dst.length ≤ 64) :
    decode (frame dst 65 variables) (residual s r) =
    (s.update dst r (s.regs r-1)).config := by
  apply frame_eq
  · simp [residual, CounterState.values, CounterState.update, show 11 ≠ r from by omega]
    omega
  · intro i bound tail
    have hv : i ≠ 11 := by omega
    by_cases eq : i = r <;> simp [variables, packAfter, CounterState.values,
      CounterState.update, Turing.RegisterMachine.write, residual, hv, eq, show r ≠ 11 from by omega]

def Valid : Instruction → Prop
  | .inc r dst => r < 11 ∧ dst.length ≤ 64
  | .decNZ r _ nz => r < 11 ∧ nz.length ≤ 64
  | _ => True

instance (instr : Instruction) : Decidable (Valid instr) := by
  cases instr <;> unfold Valid <;> infer_instance

theorem counter_increment (s : CounterState) (r : Nat) (dst : String)
    (checked : verifySite s.pc (.inc r dst) = true) (wf : Valid (.inc r dst)) :
    PositiveReach s.config (s.update dst r (s.regs r + 1)).config := by
  have h := positive_edge (verifySite_first checked) s.values
  rw [inc_target s r wf.1 dst wf.2] at h
  exact h

theorem counter_decrement_zero (s : CounterState) (r : Nat) (positive zero : String)
    (checked : verifySite s.pc (.decNZ r zero positive) = true)
    (wf : Valid (.decNZ r zero positive)) (empty : s.regs r = 0) :
    PositiveReach s.config ({s with pc := zero} : CounterState).config := by
  have h := positive_edge (verifySite_first checked).1 s.values
  rw [zero_frame s r wf.1 empty s.pc, zero_frame s r wf.1 empty zero] at h
  exact h

theorem counter_decrement_positive (s : CounterState) (r : Nat) (positive zero : String)
    (checked : verifySite s.pc (.decNZ r zero positive) = true)
    (wf : Valid (.decNZ r zero positive)) (nonempty : s.regs r ≠ 0) :
    PositiveReach s.config (s.update positive r (s.regs r - 1)).config := by
  have h := positive_edge (verifySite_first checked).2 (residual s r)
  rw [dec_source s r wf.1 nonempty, dec_target s r wf.1 positive wf.2] at h
  exact h

theorem counter_jump (s : CounterState) (dst : String)
    (checked : verifySite s.pc (.jmp dst) = true) :
    PositiveReach s.config ({s with pc := dst} : CounterState).config :=
  positive_edge (verifySite_first checked) s.values

end I3_276.VM
