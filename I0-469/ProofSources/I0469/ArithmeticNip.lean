module
public import I0469.ArithmeticCommandEntry
public import I0469.ArithmeticCompare

@[expose] public section
namespace PalomarI0469.ArithmeticMachine

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open I0451.Arithmetization (cantorLeft cantorRight)
open I0451.Runtime (putRegister putRegister_overwrite)
open NativeControl (bits Site)
open NativeDispatch (Handler)
open NativeReader (Reader)

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable def nipRegisters (r : Fin 9 → V) : Fin 9 → V :=
  putRegister (putRegister r 2 (cantorRight (r 2))) 5 (cantorLeft (r 2))

/-- The NIP gate halts exactly on a contradiction in the cache. On a
miss it performs the literal pop and returns both scratches clear. -/
theorem AtRegisters.nip {reserve : List V} {r : Fin 9 → V} (h : AtRegisters (0 : V) reserve Handler.nip.site r)
    (nonempty : reserve ≠ []) (scratch6 : r 6 = 0) (scratch7 : r 7 = 0) :
    if r 5 = 1 then arithmeticHalting.val.Evalb (![] : Fin 0 → V)
    else AtRegisters (0 : V) reserve (Seed.site .fresh) (nipRegisters r) := by
  let gate := bits "111010010110000"
  let stop := bits "1110100101101"
  have increment : NativeControl.Increment (bits "11101001010") gate 6 := by decide +kernel
  have compare : NativeControl.Compare gate stop Reader.pop.entry 5 6 :=
    NativeControl.comparison_sound (by decide +kernel)
  have initial : AtRegisters (0 : V) reserve (bits "11101001010") r :=
    ModelAt.relabel h (by decide +kernel) (by decide +kernel)
  let marked := putRegister r 6 (r 6 + 1)
  have hitSite : AtRegisters (0 : V) reserve gate marked := initial.increment increment nonempty (by decide)
  have branches := hitSite.compare compare (by decide) nonempty (by decide) (by decide)
  have test : (marked 5 = marked 6) ↔ r 5 = 1 := by simp [marked, putRegister, scratch6]
  have cleared : compareClear 5 6 marked = putRegister r 5 0 := by
    funext i
    by_cases first : i = 5 <;> by_cases second : i = 6 <;>
      simp_all [compareClear, marked, putRegister]
  simp only [test, cleared] at branches
  by_cases refutes : r 5 = 1
  · rw [if_pos refutes] at branches ⊢
    exact ModelAt.halts branches (by decide +kernel)
  · rw [if_neg refutes] at branches ⊢
    have read := branches.read .pop nonempty (by simpa [putRegister] using scratch6) (by simpa [putRegister] using scratch7)
    have shape : readRegisters .pop (putRegister r 5 0) = nipRegisters r := by
      funext i
      by_cases onStack : i = 2 <;> by_cases cache : i = 5 <;>
        simp_all [readRegisters, nipRegisters, NativeReader.Reader.source, NativeReader.Reader.destination, putRegister]
    exact shape ▸ read.return_nip

end PalomarI0469.ArithmeticMachine
