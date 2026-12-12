module

public import Cryptids.Zf173.Core.RMDefs
public import Turing.RegisterMachine.Bypass
public import Turing.RegisterMachine.Renaming

/-! The finite Cryptids register machine agrees with the native Turing semantics. -/

@[expose] public section

namespace TuringCryptids.RegisterMachine
open ZfcIndependentTm.VMCorrectness
open Turing.RegisterMachine (Instruction Program State)

variable {R P : Nat}

def instruction : RMInstr R P → Instruction (Fin R) (Fin P)
  | .inc r next => .inc r next
  | .decNZ r zero positive => .decNZ r zero positive
  | .jmp next => .jmp next
  | .halt => .halt

def program (source : RMProg R P) : Program (Fin R) (Fin P) :=
  fun pc => instruction (source pc)

def state (source : RMState R P) : State (Fin R) (Fin P) :=
  ⟨source.pc, source.regs⟩

/-- Present a native instruction to a consumer of the upstream register types. -/
@[simp] def encodeInstruction : Instruction (Fin R) (Fin P) → RMInstr R P
  | .inc r next => .inc r next
  | .decNZ r zero positive => .decNZ r zero positive
  | .jmp next => .jmp next
  | .halt => .halt

def encodeProgram (source : Program (Fin R) (Fin P)) : RMProg R P :=
  fun pc => encodeInstruction (source pc)

def encodeState (source : State (Fin R) (Fin P)) : RMState R P :=
  ⟨source.pc, source.regs⟩

@[simp] theorem instruction_encodeInstruction (source : Instruction (Fin R) (Fin P)) :
    instruction (encodeInstruction source) = source := by
  cases source <;> rfl

@[simp] theorem program_encodeProgram (source : Program (Fin R) (Fin P)) :
    program (encodeProgram source) = source := by
  funext pc
  exact instruction_encodeInstruction (source pc)

@[simp] theorem state_encodeState (source : State (Fin R) (Fin P)) :
    state (encodeState source) = source := by
  cases source
  rfl

theorem encodeInstruction_map (source : Instruction (Fin R) (Fin P)) (p : Fin R → Fin R) :
    encodeInstruction (source.map p id) = mapRMInstr p (encodeInstruction source) := by
  cases source <;> rfl

theorem step_map (source : RMProg R P) (s : RMState R P) :
    (rmStep source s).map state = Turing.RegisterMachine.step (program source) (state s) := by
  simp only [rmStep, Turing.RegisterMachine.step, program, state]
  cases source s.pc with
  | inc r next => rfl
  | decNZ r zero positive =>
    cases h : s.regs r <;> simp [instruction, state, h]; rfl
  | jmp next => rfl
  | halt => rfl

private theorem steps_eq_advance (source : RMProg R P) (n : Nat) (s : RMState R P) :
    rmSteps source n s = Turing.PartialRun.advance (rmStep source) s n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [rmSteps, Turing.PartialRun.advance_succ_left]
    cases rmStep source s <;> simp [ih]

theorem run_map (source : RMProg R P) (n : Nat) (s : RMState R P) :
    (rmSteps source n s).map state = Turing.PartialRun.advance (Turing.RegisterMachine.step (program source)) (state s) n := by
  rw [steps_eq_advance]
  exact Turing.PartialRun.advance_map state (step_map source) s n

private theorem source_halts_iff (source : RMProg R P) (s : RMState R P) :
    RMHalts source s ↔ Turing.PartialRun.Halts (rmStep source) s := by
  constructor
  · intro h
    induction h with
    | halt stopped => exact ⟨0, _, rfl, stopped⟩
    | step advanced _ ih =>
      obtain ⟨n, finish, ran, stopped⟩ := ih
      exact ⟨n + 1, finish, by rw [Turing.PartialRun.advance_succ_left, advanced]; exact ran, stopped⟩
  · rintro ⟨n, finish, ran, stopped⟩
    have steps : rmSteps source n s = some finish := by rwa [steps_eq_advance]
    exact (rmHalts_of_steps steps).mpr (.halt stopped)

theorem halts_iff (source : RMProg R P) (s : RMState R P) :
    RMHalts source s ↔ Turing.PartialRun.Halts (Turing.RegisterMachine.step (program source)) (state s) :=
  (source_halts_iff source s).trans (Turing.PartialRun.halts_map_iff state (step_map source) s)

theorem encodeProgram_bypass_valid {source target : Program (Fin R) (Fin P)}
    (valid : Turing.RegisterMachine.Bypasses source target) (pc : Fin P) :
    isBypassStep (encodeProgram source) (encodeProgram target) pc = true := by
  rcases valid pc with same | ⟨dst, jump, destination, nonjump⟩
  · simp [isBypassStep, encodeProgram, same]
  · simp only [isBypassStep, encodeProgram, jump, encodeInstruction, destination]
    cases h : source dst <;> simp_all

/-- A valid Cryptids jump-bypass certificate preserves halting. -/
theorem halts_bypass_iff (source target : RMProg R P)
    (valid : ∀ pc, isBypassStep source target pc = true) (s : RMState R P) :
    RMHalts source s ↔ RMHalts target s :=
  rmHalts_bypass_iff source target valid s

end TuringCryptids.RegisterMachine
