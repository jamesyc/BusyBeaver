module

public import ZF171.Verification.RegisterEquivalence
public import Turing.RegisterMachine.Checkpoints

/-!
# The canonical entry to the command-word enumerator

The initial register values are physical. The prefix below runs 205 instructions
of the physical inline program. We then undo its jump bypasses and the physical
register permutation, identifying logical register 0 as the candidate-word counter.
-/

@[expose] public section

namespace ZF171.Verification

open ZF171.VM.TreeData

open ZfcIndependentTm ZfcIndependentTm.VMCorrectness

def canonicalState : RMState registerCount registerProgramSize :=
  ⟨21, fun r => if r.val = 0 then 2 else 0⟩

def physicalCanonical : RMState registerCount registerProgramSize :=
  ⟨canonicalState.pc, fun r => canonicalState.regs (logicalRegister r)⟩

open Turing.PartialRun (Schedule)
open TuringCryptids.RegisterMachine (state encodeState)

private theorem prefixCheck {k : Nat} {x y : RMState registerCount registerProgramSize}
    (ran : Turing.PartialRun.advance (Turing.RegisterMachine.step nativeInlineRegisterProgram) (state x) k = some (state y)) :
    ((rmSteps program k x).map (rmStateEq · y)).getD false = true := by
  have mapped := TuringCryptids.RegisterMachine.run_map program k x
  rw [program, inlineRegisterProgram, TuringCryptids.RegisterMachine.program_encodeProgram,
    ran] at mapped
  change (rmSteps program k x).map state = some (state y) at mapped
  have steps : rmSteps program k x = some y := by
    cases ran : rmSteps program k x with
    | none => simp [ran] at mapped
    | some finish =>
      have equal := Option.some.inj (show some (state finish) = some (state y) by
        simpa only [ran, Option.map_some] using mapped)
      have decoded := congrArg encodeState equal
      cases finish
      cases y
      exact congrArg some decoded
  simp [steps, rmStateEq]

private def checkpoint_16 : RMState registerCount registerProgramSize :=
  ⟨12, fun r => [2, 0, 2, 0, 0, 0, 0, 0, 7].getD r.val 0⟩

private def checkpoint_32 : RMState registerCount registerProgramSize :=
  ⟨19, fun r => [3, 0, 2, 0, 0, 0, 0, 0, 4].getD r.val 0⟩

private def checkpoint_48 : RMState registerCount registerProgramSize :=
  ⟨38, fun r => [3, 0, 2, 0, 0, 0, 1, 4, 0].getD r.val 0⟩

private def checkpoint_64 : RMState registerCount registerProgramSize :=
  ⟨2621, fun r => [3, 0, 3, 0, 0, 0, 1, 0, 5].getD r.val 0⟩

private def checkpoint_80 : RMState registerCount registerProgramSize :=
  ⟨2625, fun r => [3, 0, 4, 0, 0, 0, 1, 6, 0].getD r.val 0⟩

private def checkpoint_96 : RMState registerCount registerProgramSize :=
  ⟨14, fun r => [2, 0, 4, 0, 0, 0, 1, 0, 0].getD r.val 0⟩

private def checkpoint_112 : RMState registerCount registerProgramSize :=
  ⟨20, fun r => [0, 0, 4, 0, 0, 0, 1, 1, 0].getD r.val 0⟩

private def checkpoint_128 : RMState registerCount registerProgramSize :=
  ⟨38, fun r => [0, 0, 4, 1, 0, 0, 2, 2, 0].getD r.val 0⟩

private def checkpoint_144 : RMState registerCount registerProgramSize :=
  ⟨2620, fun r => [0, 0, 2, 1, 0, 0, 2, 0, 6].getD r.val 0⟩

private def checkpoint_160 : RMState registerCount registerProgramSize :=
  ⟨1, fun r => [0, 0, 2, 1, 0, 0, 2, 5, 1].getD r.val 0⟩

private def checkpoint_176 : RMState registerCount registerProgramSize :=
  ⟨22, fun r => [0, 0, 2, 0, 0, 0, 2, 0, 0].getD r.val 0⟩

private def checkpoint_192 : RMState registerCount registerProgramSize :=
  ⟨2625, fun r => [0, 0, 0, 0, 0, 0, 2, 2, 0].getD r.val 0⟩

private def bootSchedule :
    Schedule (Turing.RegisterMachine.State (Fin registerCount) (Fin registerProgramSize)) := [
  (16, state checkpoint_16),
  (16, state checkpoint_32),
  (16, state checkpoint_48),
  (16, state checkpoint_64),
  (16, state checkpoint_80),
  (16, state checkpoint_96),
  (16, state checkpoint_112),
  (16, state checkpoint_128),
  (16, state checkpoint_144),
  (16, state checkpoint_160),
  (16, state checkpoint_176),
  (16, state checkpoint_192),
  (13, state physicalCanonical)]

private theorem bootSchedule_valid :
    Schedule.Valid (Turing.RegisterMachine.step nativeInlineRegisterProgram) (state bootState)
      bootSchedule := by
  -- Check each short run separately so kernel evaluation stays bounded.
  repeat' first
    | exact .nil _
    | refine .cons (Schedule.checkSegment_sound Turing.RegisterMachine.State.checkEq_sound
        (by decide +kernel)) ?_

theorem starts_canonical : RMHalts program bootState ↔ RMHalts program physicalCanonical := by
  have h (s : RMState registerCount registerProgramSize) :=
    TuringCryptids.RegisterMachine.halts_iff program s
  simp only [program, inlineRegisterProgram,
    TuringCryptids.RegisterMachine.program_encodeProgram] at h
  exact (h bootState).trans (bootSchedule_valid.halts_iff.trans (h physicalCanonical).symm)

/-- Each verified segment can also be replayed in an arbitrary model of PA. -/
theorem lift_boot_segments {Q : RMState registerCount registerProgramSize → Prop}
    (lift : ∀ {k : Nat} {x y : RMState registerCount registerProgramSize},
      ((rmSteps program k x).map (rmStateEq · y)).getD false = true → Q y → Q x)
    (goal : Q physicalCanonical) : Q bootState := by
  refine bootSchedule_valid.backward (P := fun s => Q (encodeState s)) ?_ goal
  intro k x y ran hy
  exact lift (prefixCheck (by simpa only [TuringCryptids.RegisterMachine.state_encodeState]
    using ran)) hy

theorem recordBypass_valid (pc : Fin registerProgramSize) :
    isBypassStep physicalRegisterProgram inlineRegisterProgram pc = true :=
  TuringCryptids.RegisterMachine.encodeProgram_bypass_valid
    (registerDAG.inline_bypasses physicalRegister (fun _ => .halt) (by intros pc target impossible; cases impossible)) (pc.cast registerDAG_size.symm)

theorem recordPermProg_eq (pc : Fin registerProgramSize) :
    physicalRegisterProgram pc = mapRMInstr physicalRegister (logicalRegisterProgram pc) := by
  let index := pc.cast registerDAG_size.symm
  have mapped := registerDAG.program_map physicalRegister (fun _ => .halt) index
  exact (congrArg TuringCryptids.RegisterMachine.encodeInstruction mapped).trans
    (TuringCryptids.RegisterMachine.encodeInstruction_map (registerDAG.programWithFallback id (fun _ => .halt) index) physicalRegister)

theorem halts_iff_canonical : candidate.Halts ↔ RMHalts logicalRegisterProgram canonicalState := by
  have h1 := TuringCryptids.RegisterMachine.halts_bypass_iff
    physicalRegisterProgram inlineRegisterProgram recordBypass_valid physicalCanonical
  have h2 := rmHalts_congr_prog physicalRegisterProgram
    (fun pc => mapRMInstr physicalRegister (logicalRegisterProgram pc)) recordPermProg_eq physicalCanonical
  have h3 := rmHalts_perm_iff physicalRegister logicalRegister registerPermutation_left_inv registerPermutation_right_inv
    logicalRegisterProgram canonicalState
  exact halts_iff_register_program.trans (starts_canonical.trans (h1.symm.trans (h2.trans h3)))

end ZF171.Verification
