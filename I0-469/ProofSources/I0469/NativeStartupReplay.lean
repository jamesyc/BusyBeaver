module
public import I0469.ProgramBoot
public import I0469.NativeReader

@[expose] public section

set_option maxRecDepth 20000
set_option maxHeartbeats 64000000

namespace PalomarI0469.Runtime
open BinaryTape

/-- The warm-up preserves halting of the native program. The calibrated
physical address contains two redundant trailing zeros. -/
theorem native_startup_halts_iff : ProgramHalts nativeInitial ↔ ProgramHalts calibratedProgram := by
  have normal : NormalAddress nativeInitial.address := normal_zero rfl
  have size : 10 ≤ nativeInitial.bank.length := by decide +kernel
  have warm := halts_iff_after_program_run normal size native_startup_run
  exact warm.trans (program_halts_same_bits rfl rfl)

/-- The literal machine halts from blank exactly when the decoded
register program halts from its empty command address and clean counters. -/
theorem literal_halts_iff_native : Halts machine blank ↔ ProgramHalts nativeInitial :=
  literal_halts_iff_program.trans native_startup_halts_iff.symm

theorem literal_halts_iff_executable_native :
    Halts machine blank ↔
      ∃ n final, runProgram n nativeInitial = some final ∧ execute final = some none :=
  literal_halts_iff_native.trans (program_halts_iff_executable (normal_zero rfl) (by decide +kernel))

end PalomarI0469.Runtime

namespace PalomarI0469.Seed
open Runtime Decoder

theorem native_first_reader :
    ∃ s, Matches initialReserve s (.reader, { clean with nextProof := 1 }) ∧
      (BinaryTape.Halts machine blank ↔ ProgramHalts s) := by
  obtain ⟨ticks, s, path, after⟩ := native_reader_run
  have stable : ProgramHalts nativeInitial ↔ ProgramHalts s :=
    halts_iff_after_program_run (normal_zero rfl) (by decide +kernel) path
  exact ⟨s, after, literal_halts_iff_native.trans stable⟩

end PalomarI0469.Seed

namespace PalomarI0469.NativeReader
open NativeControl Runtime

/-- Blank-tape halting is equivalent to halting from the first exact exit
of the command readers: selector and operand zero, next candidate one. -/
theorem native_first_command :
    ∃ s, Matches Seed.initialReserve s Reader.operand.exit firstCommandRegisters ∧
      (BinaryTape.Halts machine blank ↔ ProgramHalts s) := by
  obtain ⟨n, reader, start, atReader⟩ := Seed.native_reader_run
  have bankEq : Seed.bank Seed.initialReserve { Seed.clean with nextProof := 1 } =
      bank Seed.initialReserve firstCommandRegisters := by decide +kernel
  have addressEq : tapeCode (Seed.site .reader) = tapeCode Reader.selector.entry := by decide +kernel
  have input : Matches Seed.initialReserve reader Reader.selector.entry firstCommandRegisters :=
    ⟨atReader.1.trans addressEq, atReader.2.trans bankEq⟩
  obtain ⟨k, s, path, atCommand⟩ := read_both (by decide +kernel) firstCommandRegisters
    (by decide +kernel) (by decide +kernel) reader input
  have remains : parsed firstCommandRegisters = firstCommandRegisters := by
    rw [parsed_registers]
    have z : firstCommandRegisters 8 = 0 := by decide +kernel
    rw [z]
    change write (write (write firstCommandRegisters 8 0) 3 (firstCommandRegisters 3 + 0))
      4 (firstCommandRegisters 4 + 0) = firstCommandRegisters
    have same : write firstCommandRegisters 8 0 = firstCommandRegisters := by
      simpa only [z] using write_same firstCommandRegisters 8
    rw [same]
    change write (write firstCommandRegisters 3 (firstCommandRegisters 3))
      4 (firstCommandRegisters 4) = firstCommandRegisters
    rw [write_same, write_same]
  have stable := halts_iff_after_program_run (normal_zero (address := nativeInitial.address) rfl)
    (by decide +kernel) (run_append start path)
  rw [remains] at atCommand
  exact ⟨s, atCommand, literal_halts_iff_native.trans stable⟩

end PalomarI0469.NativeReader
