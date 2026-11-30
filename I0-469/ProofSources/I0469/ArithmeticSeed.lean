module
public import I0469.ArithmeticRegisterLoops
public import I0469.SeedInterpreter

@[expose] public section
namespace PalomarI0469.ArithmeticMachine

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open I0451.Runtime (putRegister)
open NativeControl (Increment Decrement Jump)
open Seed (site)
open PalomarI0469.Runtime (breakOne continueOne continueZero)

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable def seedRegisters (r : Fin 9 → V) : Fin 9 → V :=
  if r 8 = 0 then putRegister (putRegister r 0 (r 0 + 1)) 8 (r 0)
  else putRegister r 8 (r 8 - 1)

private theorem copy_candidate {start : V} {reserve : List V} {r : Fin 9 → V}
    (h : AtRegisters start reserve (site .testNext) r) (nonempty : reserve ≠ []) :
    AtRegisters start reserve (site .creditNext)
      (putRegister (putRegister (putRegister r 0 0) 8 (r 8 + r 0)) 7 (r 7 + r 0)) := by
  have test : Decrement (site .testNext) (site .creditList) (site .creditNext) 0 := by decide +kernel
  have listInc : Increment (site .creditList) (site .creditScratch) 8 := by decide +kernel
  have scratchInc : Increment (site .creditScratch) (site .copyBack) 7 := by decide +kernel
  have back : Jump (site .copyBack) (site .testNext) continueOne := by decide +kernel
  let δ (i : Fin 9) : V := if i = 8 ∨ i = 7 then 1 else 0
  have cycle (s : Fin 9 → V) (atBody : AtRegisters start reserve (site .creditList) s) :
      AtRegisters start reserve (site .testNext) (scaled s δ 1) := by
    let bumped := putRegister s 8 (s 8 + 1)
    have next : putRegister bumped 7 (bumped 7 + 1) = scaled s δ 1 := by
      funext i
      by_cases list : i = 8 <;> by_cases scratch : i = 7 <;> simp_all [bumped, putRegister, scaled, δ]
    exact next ▸ ((atBody.increment listInc nonempty (by decide)).increment scratchInc nonempty (by decide)).jump back (by decide)
  have filled := h.accumulate test nonempty (by decide) (by decide) (by simp [δ]) cycle
  have same : putRegister (scaled r δ (r 0)) 0 0 =
      putRegister (putRegister (putRegister r 0 0) 8 (r 8 + r 0)) 7 (r 7 + r 0) := by
    funext i
    by_cases counter : i = 0 <;> by_cases list : i = 8 <;> by_cases scratch : i = 7 <;>
      simp_all [putRegister, scaled, δ]
  exact same ▸ filled

private theorem restore_candidate {start : V} {reserve : List V} {r : Fin 9 → V}
    (h : AtRegisters start reserve (site .creditNext) r) (nonempty : reserve ≠ []) :
    AtRegisters start reserve (site .reader)
      (putRegister (putRegister r 0 (r 0 + 1 + r 7)) 7 0) := by
  have test : Decrement (site .testScratch) (site .restoreBack) (site .reader) 7 := by decide +kernel
  have inc : Increment (site .creditNext) (site .testScratch) 0 := by decide +kernel
  have back : Jump (site .restoreBack) (site .creditNext) continueZero := by decide +kernel
  let δ (i : Fin 9) : V := if i = 0 then 1 else 0
  have cycle (s : Fin 9 → V) (atBody : AtRegisters start reserve (site .restoreBack) s) :
      AtRegisters start reserve (site .testScratch) (scaled s δ 1) := by
    have next : putRegister s 0 (s 0 + 1) = scaled s δ 1 := by
      funext i
      by_cases counter : i = 0 <;> simp [putRegister, scaled, δ, counter]
    exact next ▸ (atBody.jump back (by decide)).increment inc nonempty (by decide)
  let first := putRegister r 0 (r 0 + 1)
  have bumped : AtRegisters start reserve (site .testScratch) first := h.increment inc nonempty (by decide)
  have restored := bumped.accumulate test nonempty (by decide) (by decide) (by simp [δ]) cycle
  have same : putRegister (scaled first δ (first 7)) 7 0 = putRegister (putRegister r 0 (r 0 + 1 + r 7)) 7 0 := by
    funext i
    by_cases counter : i = 0 <;> by_cases scratch : i = 7 <;> simp_all [first, putRegister, scaled, δ]
  exact same ▸ restored

/-- The exact rehomed seed loads the next candidate through scratch 7 or
debits a pending packet, with the post-hoist increment preserved. -/
theorem AtRegisters.seed {start : V} {reserve : List V} {r : Fin 9 → V}
    (h : AtRegisters start reserve (site .fresh) r) (nonempty : reserve ≠ []) (scratch : r 7 = 0) :
    AtRegisters start reserve (site .reader) (seedRegisters r) := by
  have test : Decrement (site .fresh) (site .debitDone) (site .testNext) 8 := by decide +kernel
  by_cases empty : r 8 = 0
  · let filled := putRegister (putRegister (putRegister r 0 0) 8 (r 8 + r 0)) 7 (r 7 + r 0)
    have copied : AtRegisters start reserve (site .creditNext) filled :=
      copy_candidate (h.decrement_zero test nonempty (by decide) empty) nonempty
    have restored := restore_candidate copied nonempty
    have same : putRegister (putRegister filled 0 (filled 0 + 1 + filled 7)) 7 0 = seedRegisters r := by
      funext i
      by_cases counter : i = 0 <;> by_cases list : i = 8 <;> by_cases work : i = 7 <;>
        simp_all [filled, seedRegisters, putRegister, add_comm (1 : V)]
    exact same ▸ restored
  · have done : Jump (site .debitDone) (site .reader) breakOne := by decide +kernel
    obtain ⟨v, positive⟩ := eq_succ_of_pos (pos_iff_ne_zero.mpr empty)
    have debit := h.decrement_positive test nonempty (by decide) positive
    have result := debit.jump done (by decide)
    simpa [seedRegisters, empty, positive, add_tsub_cancel_right] using result

end PalomarI0469.ArithmeticMachine
