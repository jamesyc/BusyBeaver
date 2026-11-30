module
public import I0469.ArithmeticPair
public import I0469.ArithmeticCommandEntry
public import I0469.NativeEmit

@[expose] public section
namespace PalomarI0469.ArithmeticMachine

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open I0451.Arithmetization (cantor modelPaired)
open I0451.Runtime (putRegister)
open NativeControl (Site)
open NativeEmit (Emitter)
open NativeDispatch (Handler)

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem duplicate_entry_fits {a b : Site} {src first second : Fin 9} (route : NativeControl.Duplicate a b src first second) :
    a.length ≤ 131 := by
  obtain ⟨_, _, _, _, test, _, _, _⟩ := route.rows
  exact decoded_site_fits test.1

theorem pair_entry_fits {a b : Site} {x y out : Fin 9} (route : NativePairing.PairLoop a b x y out) : a.length ≤ 131 := by
  obtain ⟨_, _, _, _, _, gather, _, _, _, _⟩ := route.rows
  exact duplicate_entry_fits gather

noncomputable def savedRegisters (r : Fin 9 → V) : Fin 9 → V :=
  putRegister (putRegister r 1 0) 2 (cantor (r 1) (r 2))

noncomputable def emittedRegisters (p : Fin 9) (r : Fin 9 → V) : Fin 9 → V := putRegister (savedRegisters r) 1 (r p)

theorem AtRegisters.push {start : V} {reserve : List V} {r : Fin 9 → V} {entry exit : Site}
    (h : AtRegisters start reserve entry r) (route : NativeStack.Push entry exit) (nonempty : reserve ≠ [])
    (first : r 6 = 0) (second : r 7 = 0) (fits : exit.length ≤ 131) :
    AtRegisters start reserve exit (savedRegisters r) := by
  obtain ⟨pairEntry, store, hold, pairLoop, replace⟩ := route.rows
  let lifted := putRegister (putRegister r 2 0) 6 (r 6 + r 2)
  let packed := modelPaired 1 6 7 lifted
  have firstRun : AtRegisters start reserve pairEntry lifted := h.transfer hold (by decide) nonempty (pair_entry_fits pairLoop)
  have next : AtRegisters start reserve store packed :=
    firstRun.pair pairLoop (by decide) (by decide) (by decide) nonempty (transfer_entry_fits replace)
  have final := next.transfer replace (by decide) nonempty fits
  have registers : putRegister (putRegister packed 7 0) 2 (packed 2 + packed 7) = savedRegisters r := by
    funext i
    by_cases top : i = 1 <;> by_cases stack : i = 2 <;> by_cases six : i = 6 <;> by_cases seven : i = 7 <;>
      simp_all [packed, lifted, modelPaired, savedRegisters, putRegister]
  exact registers ▸ final

theorem AtRegisters.emit {start : V} {reserve : List V} {r : Fin 9 → V} {entry exit : Site} {p : Fin 9}
    (h : AtRegisters start reserve entry r) (route : NativeStack.Emit entry exit p)
    (p1 : p ≠ 1) (p2 : p ≠ 2) (p6 : p ≠ 6) (nonempty : reserve ≠ [])
    (scratch6 : r 6 = 0) (scratch7 : r 7 = 0) (fits : exit.length ≤ 131) :
    AtRegisters start reserve exit (emittedRegisters p r) := by
  obtain ⟨copy, restore, push, copyValue, restoreValue⟩ := route.rows
  let saved := savedRegisters r
  let copied := putRegister (putRegister (putRegister saved p 0) 6 (saved 6 + saved p)) 1 (saved 1 + saved p)
  have first := h.push push nonempty scratch6 scratch7 (duplicate_entry_fits copyValue)
  have middle : AtRegisters start reserve restore copied :=
    first.duplicate copyValue p6 p1 (by decide) nonempty (transfer_entry_fits restoreValue)
  have last := middle.transfer restoreValue p6.symm nonempty fits
  have registers : putRegister (putRegister copied 6 0) p (copied p + copied 6) = emittedRegisters p r := by
    funext i
    by_cases top : i = 1 <;> by_cases scratch : i = 6 <;> by_cases param : i = p <;>
      simp_all [copied, saved, savedRegisters, emittedRegisters, putRegister, p1.symm, p2.symm, p6.symm]
  exact registers ▸ last

theorem AtRegisters.emit_handler {start : V} {reserve : List V} {r : Fin 9 → V} (e : Emitter)
    (h : AtRegisters start reserve e.entry r) (nonempty : reserve ≠ []) (first : r 6 = 0) (second : r 7 = 0) :
    AtRegisters start reserve e.exit (emittedRegisters e.param r) := by
  have route : NativeStack.Emit e.entry e.exit e.param := by
    apply NativeResolver.emit_sound
    cases e <;> decide +kernel
  exact h.emit route (by cases e <;> decide) (by cases e <;> decide) (by cases e <;> decide)
    nonempty first second (by cases e <;> decide)

theorem AtRegisters.drop {start : V} {reserve : List V} {r : Fin 9 → V} (h : AtRegisters start reserve Handler.drop.site r)
    (nonempty : reserve ≠ []) (first : r 6 = 0) (second : r 7 = 0) :
    AtRegisters start reserve (Seed.site .fresh) (emittedRegisters 5 r) := by
  have emits : AtRegisters start reserve Emitter.drop.entry r := ModelAt.relabel h (by decide +kernel) (by decide)
  exact (emits.emit_handler .drop nonempty first second).return_dispatch

end PalomarI0469.ArithmeticMachine
