module
public import ZF186.Simulation.Standard.FrameEncoding
public import ZF186.Machine.Startup.SourcePrefix
public import ZF186.Simulation.Frames.Coverage
public import ZF186.Simulation.Forward.Startup
public import ZF192Support.Execution.Registers.Scheduler.Soundness
public import ZF192Support.Machine.RegisterProgram.Initial
@[expose] public section
/-! # Standard halting and the checked source program

Unconditional source jumps preserve the aligned frame. A finite jump prefix
ends at an arithmetic or halt instruction, which yields positive progress. -/
namespace M186.Source
open RegisterMachine.Source M186.Calibration
open BinaryTape M186.Control ZF186.BinaryTape ZF186.NativePhysicalLift
open RegisterMachine.SourceSimulation ZF192Support.NativeCommands
open scoped FFL.FirstOrder.Arithmetic

def sourceFrame (s : ScalarState) (n : Nat) (ρ : List Bool) : Conf :=
  frameN (align s.pc) (permute s.registers) n ρ

private theorem encode_sourceFrame (s : ScalarState) (n : Nat) (ρ : List Bool) :
    encode (M := Nat) (sourceFrame s n ρ) =
    nativeFrame (align s.pc) (permute s.registers) n (bitsCode ρ) := by
  simpa [sourceFrame] using encode_frameN (M := Nat) (align s.pc) (permute s.registers) n ρ

private theorem halt_of_execute_none {code : Instruction} {s : ScalarState}
    (h : scalarExecute code s = none) : code = .halt := by
  cases code with
  | inc _ _ => simp [scalarExecute] at h
  | dec r _ _ =>
    by_cases hz : s.registers (registerIndex r) = 0 <;> simp [scalarExecute, hz] at h
  | jump _ => simp [scalarExecute] at h
  | halt => rfl

def StandardMove (code : Instruction) (a b : Conf) : Prop :=
  if isJump code then b = a else Reach1 literal a b

theorem site_step (s : ScalarState) (bounded : s.pc < RegisterMachine.Source.programSize) {code : Instruction}
    (row : compilerProgram s.pc = some code) (n : Nat) (ρ : List Bool) :
    match scalarExecute code s with
    | none => Halts literal (sourceFrame s n ρ)
    | some t => t.pc < RegisterMachine.Source.programSize ∧ ∃ n', StandardMove code (sourceFrame s n ρ) (sourceFrame t n' ρ) := by
  cases h : scalarExecute code s with
  | none =>
    have isHalt := halt_of_execute_none h
    subst code
    obtain ⟨terminal, run, stop⟩ := aligned_halt (M := Nat) bounded row s.registers n (bitsCode ρ)
    rw [← encode_sourceFrame s n ρ] at run
    obtain ⟨hist, hh, head⟩ := run.reaches _ _ (runHistory_singleton _)
      (ZFR.ArithmeticRepresentation.modelListHead_cons _ _)
    exact nat_halts_of_history _ hist hh (by simpa only [head] using stop)
  | some t =>
    have exec := ZF192Support.NativeSource.execute_nat code s
    rw [h] at exec
    obtain ⟨pc', ht, hp, n', move⟩ :=
      execute_aligned (M := Nat) bounded row s.registers n (bitsCode ρ) _ exec
    have same : t.pc = pc' := by simpa using hp
    rw [← same, ← encode_sourceFrame s n ρ, ← encode_sourceFrame t n' ρ] at move
    refine ⟨same.symm ▸ ht, n', ?_⟩
    cases kind : isJump code with
    | false =>
      simpa [StandardMove, kind, sourceFrame, frameN] using reach1_of_model (zc_normal _ _ _) (move.positive kind)
    | true =>
      have eq : encode (M := Nat) (sourceFrame t n' ρ) = encode (sourceFrame s n ρ) := by
        simpa [AlignedMove, kind] using move
      simpa [StandardMove, kind, sourceFrame, frameN] using encode_inj (zc_normal _ _ _) (zc_normal _ _ _) eq

private theorem jump_prefix {pc dst : Nat} (path : JumpPath compilerProgram pc dst)
    (bound : pc < RegisterMachine.Source.programSize) (regs : Fin 9 → Nat) :
    dst < RegisterMachine.Source.programSize ∧ align pc = align dst ∧
      (¬ Terminates (scalarNext compilerProgram) ⟨pc, regs⟩ →
       ¬ Terminates (scalarNext compilerProgram) ⟨dst, regs⟩) := by
  induction path with
  | refl pc => exact ⟨bound, rfl, id⟩
  | @step pc mid final row tail ih =>
    obtain ⟨_, _, code, codeRow, valid, matchRow⟩ := checked (checked_at pc bound)
    have hc : code = .jump mid := Option.some.inj (codeRow.symm.trans row)
    subst code
    have next : scalarNext compilerProgram ⟨pc, regs⟩ = some ⟨mid, regs⟩ := by
      simp [scalarNext, row, scalarExecute]
    obtain ⟨fin, same, transfer⟩ := ih valid
    exact ⟨fin, matchRow.trans same, fun no => transfer (fun yes => no (.more next yes))⟩

theorem terminates_halts {s : ScalarState} (h : Terminates (scalarNext compilerProgram) s) :
    s.pc < RegisterMachine.Source.programSize → ∀ n ρ, Halts literal (sourceFrame s n ρ) := by
  induction h with
  | @done s endRun =>
    intro hs n ρ
    obtain ⟨_, _, op, row, _, _⟩ := checked (checked_at s.pc hs)
    have hnone : scalarExecute op s = none := by
      simpa [scalarNext, row] using endRun
    have step := site_step s hs row n ρ
    rw [hnone] at step
    exact step
  | @more s t next _ ih =>
    intro hs n ρ
    obtain ⟨_, _, op, row, _, _⟩ := checked (checked_at s.pc hs)
    have exec : scalarExecute op s = some t := by simpa [scalarNext, row] using next
    have facts := site_step s hs row n ρ
    rw [exec] at facts
    obtain ⟨ht, n', move⟩ := facts
    have halt := ih ht n' ρ
    unfold StandardMove at move
    split at move
    · rwa [move] at halt
    · exact halt.of_reach move.reach

theorem halts_terminates {s : ScalarState} (hs : s.pc < RegisterMachine.Source.programSize) (n : Nat) (ρ : List Bool)
    (h : Halts literal (sourceFrame s n ρ)) : Terminates (scalarNext compilerProgram) s := by
  classical
  by_contra not_done
  let Inv : Conf → Prop := fun c => ∃ t : ScalarState, t.pc < RegisterMachine.Source.programSize ∧
    ¬ Terminates (scalarNext compilerProgram) t ∧ ∃ n, c = sourceFrame t n ρ
  refine RegisterMachine.SourceSimulation.not_halts_of_positive_invariant literal Inv ?_ _
    ⟨s, hs, not_done, n, rfl⟩ h
  rintro c ⟨t, ht, hn, n', rfl⟩
  obtain ⟨⟨pc, found⟩, _, _⟩ := checked (checked_at t.pc ht)
  obtain ⟨jumps, op, row, active⟩ := skip_sound found
  obtain ⟨pcBound, same, keep⟩ := jump_prefix jumps ht t.registers
  let u : ScalarState := ⟨pc, t.registers⟩
  have not_end : ¬ Terminates (scalarNext compilerProgram) u := keep (by cases t; exact hn)
  have eq : sourceFrame t n' ρ = sourceFrame u n' ρ := by
    simp [sourceFrame, u, same]
  cases exec : scalarExecute op u with
  | none => exact False.elim (not_end (.done (by simpa [scalarNext, u, row] using exec)))
  | some v =>
    have facts := site_step u pcBound row n' ρ
    rw [exec] at facts
    obtain ⟨hv, n'', moved⟩ := facts
    have move : Reach1 literal (sourceFrame u n' ρ) (sourceFrame v n'' ρ) := by
      simpa [StandardMove, active] using moved
    have next : scalarNext compilerProgram u = some v := by simpa [scalarNext, u, row] using exec
    exact ⟨_, eq.symm ▸ move, v, hv, (fun endRun => not_end (.more next endRun)), n'', rfl⟩

private theorem initial_frame_eq :
    sourceFrame (ZF192Support.NativeCommands.scalar (ZF192Support.NativeCommands.nativeCheckpoint (M := Nat)))
      Startup.startupPadding Startup.rightTail =
    frameN sourceStart.pc sourceStart.registers Startup.startupPadding Startup.rightTail := by
  change frameN (align 25) (permute (ZF192Support.NativeCommands.nativeCheckpoint (M := Nat)).registers) _ _ = _
  rw [startup_pc_eq, startup_registers_eq]
  simp

/-- Exact blank halting is equivalent to termination of the verified source
search. The contextual control bridge is checked inside Lean. -/
theorem blank_halts_iff_checkpoint :
    Halts literal (zc 0 [] []) ↔ Terminates (scalarNext compilerProgram)
      (ZF192Support.NativeCommands.scalar (ZF192Support.NativeCommands.nativeCheckpoint (M := Nat))) := by
  have reach := Startup.blank_to_frame
  rw [← initial_frame_eq] at reach
  constructor
  · intro h
    exact halts_terminates (by decide) Startup.startupPadding Startup.rightTail
      (RegisterMachine.SourceSimulation.halt_after_reach reach h)
  · intro h
    exact (terminates_halts h (by decide) Startup.startupPadding Startup.rightTail).of_reach reach


/-- Blank halting agrees with termination from the original candidate-two seed. -/
theorem blank_halts_iff_nine_register_cfg :
    Halts literal (zc 0 [] []) ↔ Terminates (scalarNext compilerProgram)
      (ZF192Support.NativeCommands.scalar (ZF192Support.NativeCommands.nativeInitial (M := Nat))) := by
  rw [blank_halts_iff_checkpoint]
  have prefixRun :
      scalarRun (scalarNext compilerProgram) 70 (scalar (nativeInitial (M := Nat))) =
        some (scalar (nativeCheckpoint (M := Nat))) := native_prefix
  exact (terminates_iff_of_run prefixRun).symm

end M186.Source
