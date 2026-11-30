module
public import I0469.NativeAX
public import I0469.NativeMP
public import I0469.NativeDrop
public import I0469.NativeNip
public import I0469.ExtraTransition
public import I0469.NativeSchedulerPrep
public import I0469.NativeStartupReplay
public import I0469.SchedulerSimulation

@[expose] public section
namespace PalomarI0469.NativeScheduler
open NativeControl NativeDispatch NativeSchedulerPrep SchedulerSimulation PalomarI0469.Runtime

set_option maxRecDepth 10000

def arguments (r : Registers) : Registers := write (prepared r) 3 (prepared r 3 - 4)

def command : Handler → Registers → Option Registers
  | .mp, r => some (NativeMP.result r)
  | .drop, r => some (NativeStack.emitted 5 r)
  | .nip, r => if r 5 = 1 then none else some (NativeNip.result r)
  | .extra, r => some (NativeExtra.evaluate r)
  | .ax, r => some (NativeAX.evaluate r)

def step (r : Registers) : Option Registers := command (select (prepared r 3)) (arguments r)

def Clean (r : Registers) : Prop := r 3 = 0 ∧ r 6 = 0 ∧ r 7 = 0

theorem scratch_ready (r : Registers) (good : Clean r) : arguments r 6 = 0 ∧ arguments r 7 = 0 := by
  have before : seeded r 6 = 0 ∧ seeded r 7 = 0 := by
    unfold seeded
    split <;> simp [good.2.1, good.2.2]
  unfold arguments prepared
  rw [NativeReader.parsed_registers]
  simpa using before

theorem no_mode (r : Registers) (h : select (prepared r 3) ≠ .ax) : arguments r 3 = 0 := by
  have small : prepared r 3 - 4 = 0 := by
    generalize eq : prepared r 3 = n at h ⊢
    rcases n with _ | _ | _ | _ | n
    · decide
    · decide
    · decide
    · decide
    · exact (h rfl).elim
  simp [arguments, small]

def View (reserve : List Nat) (s : ProgramState) (r : Registers) : Prop :=
  Matches reserve s (Seed.site .fresh) r ∧ Clean r

private theorem simulates {reserve : List Nat} (nonempty : reserve ≠ []) : Simulates step (View reserve) := by
  intro s r input
  obtain ⟨n, atHandler, positive, entry, represented⟩ :=
    to_handler input.1 nonempty input.2.2.1 input.2.2.2
  let args := arguments r
  change Matches reserve atHandler (select (prepared r 3)).site args at represented
  have scratch : args 6 = 0 ∧ args 7 = 0 := scratch_ready r input.2
  have advance {site : Site} {result : Registers} (entered : Matches reserve atHandler site args)
      (path : Advances reserve site args (Seed.site .fresh) result) (valid : Clean result) :
      ∃ k t, 0 < k ∧ runProgram k s = some t ∧ View reserve t result := by
    obtain ⟨k, t, run, atExit⟩ := path atHandler entered
    exact ⟨n + k, t, by omega, run_append entry run, atExit, valid⟩
  have plain (h : select (prepared r 3) ≠ .ax) : Clean args := ⟨no_mode r h, scratch⟩
  unfold step
  rw [show arguments r = args from rfl]
  cases selected : select (prepared r 3) with
  | mp =>
    have valid := plain (by rw [selected]; intro impossible; cases impossible)
    refine advance (by simpa only [selected] using represented)
      (NativeMP.run nonempty args scratch.1 scratch.2) ?_
    unfold NativeMP.result
    split <;> simp [Clean, NativeMP.cleared, NativeStack.emitted, NativeStack.saved, valid.1, scratch.1, scratch.2]
  | drop =>
    have valid := plain (by rw [selected]; intro impossible; cases impossible)
    exact advance (by simpa only [selected] using represented) (NativeDrop.run nonempty args scratch.1 scratch.2)
      (by simpa [Clean, NativeStack.emitted, NativeStack.saved] using valid)
  | nip =>
    have valid := plain (by rw [selected]; intro impossible; cases impossible)
    have ready : Matches reserve atHandler Handler.nip.site args := by simpa only [selected] using represented
    by_cases hit : args 5 = 1
    · simp only [command, ite_eq_left hit]
      obtain ⟨n', t, path, stopped⟩ := NativeNip.halt nonempty args scratch.1 hit atHandler ready
      exact ⟨n + n', t, run_append entry path, stopped⟩
    · simp only [command, ite_eq_right hit]
      exact advance ready (NativeNip.miss nonempty args scratch.1 scratch.2 hit)
        (by simpa [Clean, NativeNip.result] using valid)
  | extra =>
    have valid := plain (by rw [selected]; intro impossible; cases impossible)
    exact advance (by simpa only [selected] using represented) (NativeExtra.run nonempty args scratch.1 scratch.2)
      (by rw [ExtraOutput.output args valid.1]; simpa [Clean, ExtraOutput.store] using valid)
  | ax =>
    exact advance (by simpa only [selected] using represented) (NativeAX.run nonempty args scratch.1 scratch.2)
      (NativeAX.finish_clears (NativeAX.constructed args))

theorem clean_after {r t : Registers} (ready : Clean r) (moved : step r = some t) : Clean t := by
  let source : ProgramState := ⟨Seed.site .fresh, bank [0] r⟩
  have run := simulates (reserve := [0]) (by decide) source r ⟨⟨rfl, rfl⟩, ready⟩
  rw [moved] at run
  obtain ⟨_, _, _, _, next⟩ := run
  exact next.2

def cleanRegisters : Registers := fun _ => 0

def Halts : Prop := ∃ n, iterate step n cleanRegisters = none

/-- Blank-tape halting is exactly the termination of the source's
numeric scheduler, with MP, DROP, NIP, EXTRA and AX. -/
theorem literal_halts_iff : BinaryTape.Halts machine blank ↔ Halts := by
  have view : View Seed.initialReserve nativeInitial cleanRegisters := by
    exact ⟨⟨by decide +kernel, by decide +kernel⟩, rfl, rfl, rfl⟩
  have commands := simulates (reserve := Seed.initialReserve) (by decide +kernel)
  exact literal_halts_iff_native.trans ((program_halts_iff_executable (normal_zero rfl) (by decide +kernel)).trans
    (stops_iff_iterate commands view))

end PalomarI0469.NativeScheduler
