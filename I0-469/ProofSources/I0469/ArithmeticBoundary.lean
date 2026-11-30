module
public import I0469.ArithmeticNumeric
public import I0469.ProgramBoot
public import I0469.ProgramInterpreter

@[expose] public section
namespace PalomarI0469.ArithmeticMachine

open BinaryTape Runtime Decoder
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem run_frames {n span : Nat} {s last : ProgramState}
    (ran : runProgram n s = some last) (normal : NormalAddress s.address)
    (size : 10 ≤ s.bank.length) (safe : 131 ≤ span) (fits : s.address.length ≤ span) :
    ∃ endSpan, span ≤ endSpan ∧ last.address.length ≤ endSpan ∧
      Reach unmerged (s.frame span) (last.frame endSpan) := by
  induction n generalizing s span with
  | zero =>
    have same : s = last := Option.some.inj ran
    subst last
    exact ⟨span, le_rfl, fits, Reach.refl _ _⟩
  | succ n ih =>
    cases ranStep : execute s with
    | none => simp [runProgram, ranStep] at ran
    | some result =>
      cases result with
      | none => simp [runProgram, ranStep] at ran
      | some payload =>
        obtain ⟨mid, growth⟩ := payload
        have step := (execute_iff_step normal size).mp ranStep
        obtain ⟨midSpan, large, midFits, midNormal, midSize, _, first⟩ := step.realize span safe fits
        have tail : runProgram n mid = some last := by simpa [runProgram, ranStep] using ran
        obtain ⟨endSpan, beyond, finalFits, rest⟩ := ih tail midNormal (midSize.symm ▸ size)
          (safe.trans large) midFits
        exact ⟨endSpan, large.trans beyond, finalFits, first.reach.trans rest⟩

/-- The post-calibration search returns to its fresh command entry after
73 register instructions. The prefix leaves candidates below four behind. -/
def freshBoundary : ProgramState :=
  ⟨List.replicate 4 false, initialBank.take 192 ++ [0, 0, 0, 0, 1, 0, 0, 0, 4]⟩

theorem fresh_boundary_program : runProgram 73 calibratedProgram = some freshBoundary := by
  decide +kernel

private theorem fresh_boundary_packed : ∃ n span : Nat, 131 ≤ span ∧
    packedRun machine n start = some (pack (freshBoundary.frame span)) := by
  have shape : calibratedProgram.frame 131 = registerFrame calibratedWord calibratedGap calibratedBank := by
    decide +kernel
  obtain ⟨span, big, _, n, run⟩ := run_frames (span := 131) fresh_boundary_program
    (canonical_path_address calibrated_first_instruction) (by decide +kernel) (by decide) (by decide)
  have trace := (pack_run unmerged n (calibratedProgram.frame 131)).symm.trans (congrArg (Option.map pack) run)
  rw [shape, calibrated_layout] at trace
  have startFrame : calibrationExit = (root, calibrationExit.2.1, calibrationExit.2.2) := rfl
  rw [startFrame] at trace
  have endpoint : (pack (freshBoundary.frame span)).1 = root := rfl
  let final := pack (freshBoundary.frame span)
  have shapeFinal : final = (root, final.2.1, final.2.2) := by
    exact Prod.ext endpoint rfl
  change packedRun unmerged n (root, calibrationExit.2.1, calibrationExit.2.2) = some final at trace
  rw [shapeFinal] at trace
  obtain ⟨k, literal⟩ := compiled_between_roots trace
  rw [← startFrame, ← shapeFinal] at literal
  exact ⟨1005660 + k, span, big, join packed_calibration_exact literal⟩

open I0451.Arithmetization
open ArithmeticHalting (table)

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

attribute [local irreducible] modelConfig modelRepeat trace

private theorem pack_cast (word : List Bool) (tail : Nat) :
    modelPack word (tail : V) = (word.foldr pushBit tail : Nat) := by
  induction word with
  | nil => rfl
  | cons bit rest ih => simp [modelPack_cons, ih, pushBit, modelPush, add_comm]

private theorem blocks_cast (bank : List Nat) :
    modelBlocks (bank.map fun n : Nat => (n : V)) 0 = modelPack (registerBlocks bank) 0 := by
  induction bank with
  | nil => rfl
  | cons n rest ih =>
    simp only [List.map_cons, modelBlocks, registerBlocks, modelPack_append, modelPack_cons, ih,
      ← Nat.cast_succ, modelRepeat_nat]

private theorem frame_cast (s : ProgramState) (span : Nat) :
    modelFrame s.address ((span - s.address.length : Nat) : V) (s.bank.map fun n : Nat => (n : V)) =
      modelConfig (pack (s.frame span)).1 ((pack (s.frame span)).2.1 : V) ((pack (s.frame span)).2.2 : V) := by
  unfold modelFrame ProgramState.frame registerFrame
  rw [pack_zc, blocks_cast, modelRepeat_nat, ← modelPack_append, ← modelPack_append]
  have castBits := pack_cast (V := V)
    ((s.address ++ List.replicate (span - s.address.length) false) ++ registerBlocks s.bank) 0
  simpa only [tapeCode, Nat.cast_zero, show ([true].foldr pushBit 0 : Nat) = 1 from rfl, Nat.cast_one,
    List.append_assoc] using congrArg (modelConfig root 1) castBits

/-- A marked fresh command entry with a sufficiently large blank gap
is available in every model of the arithmetic base. -/
theorem model_fresh_boundary : ∃ t gap : V, (131 : V) ≤ gap ∧ atTime table t =
    modelFrame [] gap (freshBoundary.bank.map fun n : Nat => (n : V)) := by
  obtain ⟨n, span, big, ran⟩ := fresh_boundary_packed
  have frame := frame_cast (V := V) freshBoundary span
  have replay := (model_checkpoint (V := V) ran).trans frame.symm
  have eq : modelFrame freshBoundary.address ((span - freshBoundary.address.length : Nat) : V)
      (freshBoundary.bank.map fun n : Nat => (n : V)) =
      modelFrame [] (span : V) (freshBoundary.bank.map fun n : Nat => (n : V)) := by
    simp only [freshBoundary, modelFrame, List.length_replicate, modelPack_nil, ← modelRepeat_nat, ← modelRepeat_add]
    rw [← Nat.cast_add, Nat.sub_add_cancel (by omega : 4 ≤ span)]
  exact ⟨n, span, Nat.cast_le.mpr big, replay.trans eq⟩

end PalomarI0469.ArithmeticMachine
