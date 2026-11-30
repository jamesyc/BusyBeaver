module
public import I0469.ArithmeticCons
public import I0469.ArithmeticNip

@[expose] public section
namespace PalomarI0469.ArithmeticMachine

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open I0451.Arithmetization (cantor cantorRight cantorLeft)
open I0451.Runtime (putRegister)
open NativeControl (bits)
open NativeDispatch (Handler)
open NativeEmit (Emitter)

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable def probeCode (r : Fin 9 → V) : V := 4 * cantor (r 4) (r 1)

def mpCleared (r : Fin 9 → V) : Fin 9 → V := putRegister (putRegister r 1 0) 5 0

noncomputable def mpRegisters (r : Fin 9 → V) : Fin 9 → V :=
  if r 5 = probeCode r then emittedRegisters 4 (mpCleared r) else mpCleared r

/-- MP tests the literal implication probe and emits the operand on
the success branch. Both branches clear the probe and cache. -/
theorem AtRegisters.mp {start : V} {reserve : List V} {r : Fin 9 → V} (h : AtRegisters start reserve Handler.mp.site r)
    (nonempty : reserve ≠ []) (first : r 6 = 0) (second : r 7 = 0) :
    AtRegisters start reserve (Seed.site .fresh) (mpRegisters r) := by
  let gate := bits "111111000"
  have load : NativeControl.Transfer (bits "1111100") gate 1 6 := NativeResolver.transfer_sound (by decide +kernel)
  have compare : NativeControl.Compare gate Emitter.commit.entry (Seed.site .fresh) 5 6 :=
    NativeControl.comparison_sound (by decide +kernel)
  have make : NativeCons.resolve Emitter.probe.exit 0 = some (bits "1111100") := by decide +kernel
  have initial : AtRegisters start reserve Emitter.probe.entry r := ModelAt.relabel h (by decide +kernel) (by decide)
  let prepared := emittedRegisters 4 r
  have emitted : AtRegisters start reserve Emitter.probe.exit prepared := initial.emit_handler .probe nonempty first second
  have left : prepared 6 = 0 := by simpa [prepared, emittedRegisters, savedRegisters, putRegister] using first
  have right : prepared 7 = 0 := by simpa [prepared, emittedRegisters, savedRegisters, putRegister] using second
  have written := emitted.cons_resolved make nonempty left right (by decide)
  let probe := putRegister r 1 (probeCode r)
  have shape : putRegister (consRegisters prepared) 1 (consRegisters prepared 1 + (0 : V)) = probe := by
    funext i
    by_cases top : i = 1 <;> by_cases stack : i = 2 <;>
      simp_all [prepared, emittedRegisters, savedRegisters, consRegisters, putRegister, probe, probeCode]
  rw [Nat.cast_zero, shape] at written
  let staged := putRegister (putRegister probe 1 0) 6 (probe 6 + probe 1)
  have ready : AtRegisters start reserve gate staged := written.transfer load (by decide) nonempty (by decide)
  have tested := ready.compare compare (by decide) nonempty (by decide) (by decide)
  have check : staged 5 = staged 6 ↔ r 5 = probeCode r := by simp [staged, probe, putRegister, first]
  have clear : compareClear 5 6 staged = mpCleared r := by
    funext i
    by_cases top : i = 1 <;> by_cases cache : i = 5 <;> by_cases scratch : i = 6 <;>
      simp_all [staged, probe, compareClear, mpCleared, putRegister]
  simp only [check, clear] at tested
  by_cases matchCode : r 5 = probeCode r
  · rw [if_pos matchCode] at tested
    have s6 : mpCleared r 6 = 0 := by simpa [mpCleared, putRegister] using first
    have s7 : mpCleared r 7 = 0 := by simpa [mpCleared, putRegister] using second
    have finish := tested.emit_handler .commit nonempty s6 s7
    have root : AtRegisters start reserve (Seed.site .fresh) (emittedRegisters 4 (mpCleared r)) :=
      ModelAt.relabel finish (by decide +kernel) (by decide)
    simpa only [mpRegisters, if_pos matchCode] using root
  · simpa only [mpRegisters, if_neg matchCode] using tested

end PalomarI0469.ArithmeticMachine
