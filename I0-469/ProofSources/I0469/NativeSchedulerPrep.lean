module
public import I0469.NativeDispatch

@[expose] public section
namespace PalomarI0469.NativeSchedulerPrep
open NativeControl NativeReader NativeDispatch PalomarI0469.Runtime

set_option maxRecDepth 10000

private def seedView (r : Registers) : Seed.Registers :=
  ⟨r 0, r 8, r 6, r 7, fun i => r ⟨i.val + 1, by omega⟩⟩

def seeded (r : Registers) : Registers :=
  if r 8 = 0 then write (write r 0 (r 0 + 1)) 8 (r 0) else write r 8 (r 8 - 1)

private theorem seedView_bank (reserve : List Nat) (r : Registers) :
    Seed.bank reserve (seedView r) = bank reserve r := by
  simp [Seed.bank, Seed.middle, seedView, bank] <;> constructor <;> apply congrArg r <;> decide

private theorem read_entry {reserve : List Nat} {s : ProgramState} {r : Registers}
    (atFresh : Matches reserve s (Seed.site .fresh) r) (nonempty : reserve ≠ [])
    (first : r 6 = 0) (second : r 7 = 0) :
    ∃ n t, 0 < n ∧ runProgram n s = some t ∧ Matches reserve t Reader.selector.entry (seeded r) := by
  have view : Seed.Matches reserve s (.fresh, seedView r) :=
    ⟨atFresh.1, atFresh.2.trans (seedView_bank reserve r).symm⟩
  have entry : tapeCode (Seed.site .reader) = tapeCode Reader.selector.entry := by decide +kernel
  have positive (n : Nat) (t : ProgramState) (run : runProgram n s = some t)
      (atRead : tapeCode t.address = tapeCode Reader.selector.entry) : 0 < n := by
    cases n with
    | succ n => exact Nat.zero_lt_succ _
    | zero =>
      have eq : s = t := Option.some.inj run
      have distinct : tapeCode (Seed.site .fresh) ≠ tapeCode Reader.selector.entry := by decide +kernel
      have fromStart : tapeCode s.address = tapeCode Reader.selector.entry := by simpa only [eq] using atRead
      exact (distinct (atFresh.1.symm.trans fromStart)).elim
  by_cases empty : r 8 = 0
  · obtain ⟨n, t, _, run, atRead⟩ := Seed.executable_fresh_empty view nonempty empty first second
    have address := atRead.1.trans entry
    have packed : Seed.bank reserve { seedView r with nextProof := r 0 + 1, proofList := r 0 } =
        bank reserve (seeded r) := by
      simp [Seed.bank, Seed.middle, seedView, seeded, empty, bank, write] <;>
        constructor <;> apply congrArg r <;> decide
    exact ⟨n, t, positive n t run address, run, address, atRead.2.trans packed⟩
  · obtain ⟨n, t, _, run, atRead⟩ := Seed.executable_fresh_nonempty view nonempty empty
    have address := atRead.1.trans entry
    have packed : Seed.bank reserve { seedView r with proofList := r 8 - 1 } =
        bank reserve (seeded r) := by
      simp [Seed.bank, Seed.middle, seedView, seeded, empty, bank, write] <;>
        constructor <;> apply congrArg r <;> decide
    exact ⟨n, t, positive n t run address, run, address, atRead.2.trans packed⟩

def prepared (r : Registers) : Registers := parsed (seeded r)

/-- Every command starts by loading or debiting the proof-list header,
decoding its first two words and selecting the corresponding handler. -/
theorem to_handler {reserve : List Nat} {s : ProgramState} {r : Registers}
    (atFresh : Matches reserve s (Seed.site .fresh) r) (nonempty : reserve ≠ [])
    (first : r 6 = 0) (second : r 7 = 0) :
    ∃ n t, 0 < n ∧ runProgram n s = some t ∧
      Matches reserve t (select (prepared r 3)).site (write (prepared r) 3 (prepared r 3 - 4)) := by
  obtain ⟨n, middle, positive, run, atRead⟩ := read_entry atFresh nonempty first second
  have clean₁ : seeded r 6 = 0 := by unfold seeded; split <;> simpa using first
  have clean₂ : seeded r 7 = 0 := by unfold seeded; split <;> simpa using second
  obtain ⟨k, t, tail, matched⟩ := ((read_both nonempty (seeded r) clean₁ clean₂).trans
    (NativeDispatch.run nonempty (prepared r))) middle atRead
  exact ⟨n + k, t, by omega, run_append run tail, matched⟩

end PalomarI0469.NativeSchedulerPrep
