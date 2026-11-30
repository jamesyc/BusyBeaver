module
public import I0469.NativeCompare
public import I0469.NativeDispatch

@[expose] public section
namespace PalomarI0469.NativeNip
open NativeControl NativeReader NativeDispatch PalomarI0469.Runtime Decoder

set_option maxRecDepth 10000

private def site (suffix : String) : Site := bits "11101001011" ++ bits suffix

private theorem raised : Increment (bits "11101001010") (site "0000") 6 := by decide +kernel

private theorem compare : Compare (site "0000") (site "01") Reader.pop.entry 5 6 := by
  refine ⟨site "000100", site "000101", continueOne, site "000110", site "0001110",
    site "0010", site "001100", site "00111", breakOne, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact ⟨site "0001111", continueZero, by decide +kernel, by decide +kernel⟩
  · decide +kernel
  · exact ⟨site "001101", continueZero, by decide +kernel, by decide +kernel⟩
  · decide +kernel

private theorem gate {reserve : List Nat} (nonempty : reserve ≠ []) (r : Registers) (scratch : r 6 = 0) :
    Advances reserve Handler.nip.site r
      (if r 5 = 1 then site "01" else Reader.pop.entry) (write r 5 0) := by
  let marked := write r 6 (r 6 + 1)
  have entry : tapeCode Handler.nip.site = tapeCode (bits "11101001010") := by decide +kernel
  have clear : clearPair 5 6 marked = write r 5 0 := by
    funext i
    by_cases h₆ : i = 6
    · subst i
      simp [clearPair, scratch]
    · simp [clearPair, marked, write, h₆]
  have checked := compare.run (by decide) nonempty marked
  rw [clear] at checked
  have compared : (marked 5 = marked 6) ↔ r 5 = 1 := by simp [marked, scratch]
  simp only [compared] at checked
  intro s input
  exact ((raised.run nonempty r).trans checked) s ⟨input.1.trans entry, input.2⟩

/-- With a contradiction in the cache, the exact NIP branch reaches the
literal halt decoder rather than attempting a stack pop. -/
theorem halt {reserve : List Nat} (nonempty : reserve ≠ []) (r : Registers)
    (scratch : r 6 = 0) (refutation : r 5 = 1) (s : ProgramState)
    (input : Matches reserve s Handler.nip.site r) :
    ∃ n final, runProgram n s = some final ∧ execute final = some none := by
  have path := gate nonempty r scratch
  rw [ite_eq_left refutation] at path
  obtain ⟨n, final, run, stopped⟩ := path s input
  have row : decodeInstruction 118 root (tapeCode (site "01")) = some (site "01", workingStates, 0) := by
    decide +kernel
  exact ⟨n, final, run, by simp [execute, stopped.1, row, executeEffect]⟩

def result (r : Registers) : Registers :=
  let next := M6.Source.Cantor.decode (r 2)
  write (write r 2 next.2) 5 next.1

private theorem pop_result (r : Registers) : readResult .pop (write r 5 0) = result r := by
  have stack : write r 5 0 2 = r 2 := by simp
  simp only [readResult, Reader.source, Reader.destination, stack, write_at, Nat.zero_add, result]
  rw [write_comm r (by decide : (5 : Fin 9) ≠ 2), write_twice]

/-- When the cache misses the contradiction test, NIP clears the cache,
pops one proof from the WFF stack, and returns to the fresh-command site. -/
theorem miss {reserve : List Nat} (nonempty : reserve ≠ []) (r : Registers)
    (first : r 6 = 0) (second : r 7 = 0) (different : r 5 ≠ 1) :
    Advances reserve Handler.nip.site r (Seed.site .fresh) (result r) := by
  have path := gate nonempty r first
  rw [ite_eq_right different] at path
  have pop := read nonempty .pop (write r 5 0) (by simpa using first) (by simpa using second)
  rw [pop_result] at pop
  exact path.trans (pop.trans (return_nip reserve _))

end PalomarI0469.NativeNip
