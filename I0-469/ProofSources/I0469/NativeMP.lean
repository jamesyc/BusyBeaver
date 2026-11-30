module
public import I0469.NativeCompare
public import I0469.NativeCons
public import I0469.NativeDispatch
public import I0469.NativeEmit
public import I0469.NativeResolver

@[expose] public section
namespace PalomarI0469.NativeMP
open NativeControl NativeStack NativeEmit NativeDispatch PalomarI0469.Runtime M6.Source.Cantor

set_option maxRecDepth 10000

private def cmp (suffix : String) : Site := atSite (bits "111111") suffix

private theorem load_comparison : Transfer (bits "1111100") (cmp "000") 1 6 :=
  NativeResolver.transfer_sound (by decide +kernel)

private theorem comparison : Compare (cmp "000") Emitter.commit.entry (Seed.site .fresh) 5 6 := by
  refine ⟨cmp "00100", cmp "00101", continueOne, cmp "00110", cmp "001110", cmp "010", cmp "01100",
    cmp "0111", breakOne, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ?_, by decide +kernel, ?_, by decide +kernel⟩
  · exact ⟨cmp "001111", continueZero, by decide +kernel, by decide +kernel⟩
  · exact ⟨cmp "01101", continueZero, by decide +kernel, by decide +kernel⟩

def probeCode (r : Registers) : Nat := NativeFormula.imp (r 1) (r 4)

def cleared (r : Registers) : Registers := write (write r 1 0) 5 0

def result (r : Registers) : Registers :=
  if r 5 = probeCode r then emitted 4 (cleared r) else cleared r

private theorem construct_probe (r : Registers) :
    NativeCons.result (emitted 4 r) = write r 1 (probeCode r) := by
  funext i
  by_cases h₁ : i = 1 <;> by_cases h₂ : i = 2 <;>
    simp_all [NativeCons.result, emitted, saved, probeCode, write, decode_pair]

/-- MP checks the transposed implication code against the cache. It clears
the probe and cache either way, and emits the operand on a match. -/
theorem run {reserve : List Nat} (nonempty : reserve ≠ []) (r : Registers)
    (first : r 6 = 0) (second : r 7 = 0) :
    Advances reserve Handler.mp.site r (Seed.site .fresh) (result r) := by
  let prepared := emitted 4 r
  let probe := write r 1 (probeCode r)
  let staged := transfer 1 6 probe
  have prep₁ : prepared 6 = 0 := by simpa [prepared, emitted, saved] using first
  have prep₂ : prepared 7 = 0 := by simpa [prepared, emitted, saved] using second
  have make := NativeCons.mp_cons nonempty prepared prep₁ prep₂
  rw [show NativeCons.result prepared = probe from construct_probe r] at make
  have tested := comparison.run (by decide) nonempty staged
  have branch : (staged 5 = staged 6) ↔ r 5 = probeCode r := by
    simp [staged, probe, transfer, first]
  have clean : clearPair 5 6 staged = cleared r := by
    funext i
    by_cases h₁ : i = 1 <;> by_cases h₅ : i = 5 <;> by_cases h₆ : i = 6 <;>
      simp_all [clearPair, staged, probe, transfer, cleared, write]
  simp only [clean, branch] at tested
  have path : Advances reserve Emitter.probe.entry r
      (if r 5 = probeCode r then Emitter.commit.entry else Seed.site .fresh) (cleared r) :=
    (Emitter.probe.run nonempty r first second).trans
      (make.trans ((load_comparison.run (by decide) nonempty probe).trans tested))
  have start : tapeCode Handler.mp.site = tapeCode Emitter.probe.entry := by decide +kernel
  intro s input
  have input' : Matches reserve s Emitter.probe.entry r := ⟨input.1.trans start, input.2⟩
  by_cases accepted : r 5 = probeCode r
  · rw [ite_eq_left accepted] at path
    have clean₁ : cleared r 6 = 0 := by simpa [cleared] using first
    have clean₂ : cleared r 7 = 0 := by simpa [cleared] using second
    obtain ⟨n, t, advance, reached⟩ :=
      (path.trans (Emitter.commit.run nonempty (cleared r) clean₁ clean₂)) s input'
    have atFresh : tapeCode Emitter.commit.exit = tapeCode (Seed.site .fresh) := by decide +kernel
    exact ⟨n, t, advance, reached.1.trans atFresh,
      by simpa only [result, ite_eq_left accepted, Emitter.param] using reached.2⟩
  · rw [ite_eq_right accepted] at path
    simpa only [result, ite_eq_right accepted] using path s input'

end PalomarI0469.NativeMP
