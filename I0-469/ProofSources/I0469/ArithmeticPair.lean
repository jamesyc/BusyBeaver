module
public import I0469.ArithmeticRegisterLoops
public import I0469.NativePairing
public import I0451.ArithmeticPairing
public import I0451.ArithmeticValueDefinability

@[expose] public section
namespace PalomarI0469.ArithmeticMachine

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open I0451.Arithmetization (arithmeticCompare_defined modelPaired cantor cantor_zero cantor_diagonal_lt cantor_descend)
open I0451.Runtime (putRegister)

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

set_option maxHeartbeats 600000 in
/-- The literal pairing loop preserves the sum of the output and the
Cantor code of the remaining counters. The clock can be nonstandard. -/
theorem AtRegisters.pair {start : V} {reserve : List V} {s : Fin 9 → V} {entry exit : List Bool}
    {a b out : Fin 9} (h : AtRegisters start reserve entry s) (loop : NativePairing.PairLoop entry exit a b out)
    (ab : a ≠ b) (ao : a ≠ out) (bo : b ≠ out) (nonempty : reserve ≠ []) (fits : exit.length ≤ 131) :
    AtRegisters start reserve exit (modelPaired a b out s) := by
  obtain ⟨test, move, credit, back, _, gather, guard, rotate, bump, again⟩ := loop.rows
  obtain ⟨_, _, _, _, entryTest, _, _, _⟩ := gather.rows
  obtain ⟨_, _, _, rotateTest, _, _⟩ := rotate.rows
  let count := s a + s b
  let total := s out + cantor (s a) (s b)
  let states (j : V) (i : Fin 9) : V :=
    if j = 0 then s i else if i = a then 0 else if i = b then count - j
    else if i = out then total - cantor 0 (count - j) else s i
  let fill (r : Fin 9 → V) :=
    putRegister (putRegister (putRegister r b 0) a (r a + r b)) out (r out + r b)
  have fitsEntry := decoded_site_fits entryTest.1
  have fitsTest := decoded_site_fits guard.1
  have fitsMove := decoded_site_fits rotateTest.1
  have initial : states 0 = s := by funext i; simp [states]
  have graphs (i : Fin 9) : 𝚺ᴬ₁-Function₁[V] (fun j => states j i) := by
    let next (j : V) := if i = a then 0 else if i = b then count - j
      else if i = out then total - cantor 0 (count - j) else s i
    have nextDef : 𝚺ᴬ₁-Function₁[V] next := by
      by_cases atA : i = a
      · simp only [next, atA, ite_true]; definability
      by_cases atB : i = b
      · simp only [next, atA, atB, ite_false, ite_true]; definability
      by_cases atOut : i = out <;>
        simp only [next, atA, atB, atOut, ite_false, ite_true] <;> definability
    exact arithmeticCompare_defined (fun v : Fin 1 → V => v 0) (fun _ => 0) (fun _ => s i) (fun v => next (v 0))
      (by definability) (by definability) (by definability) nextDef
  have unchanged (j : V) (i : Fin 9) (ia : i ≠ a) (ib : i ≠ b) (io : i ≠ out) :
      states j i = s i := by simp [states, ia, ib, io]
  have sum (j : V) : states j a + states j b = count - j := by
    by_cases zero : j = 0 <;> simp [states, count, zero, ab.symm]
  have conservation (j : V) (fitsClock : j ≤ count) : states j out + cantor (states j a) (states j b) = total := by
    by_cases zero : j = 0
    · simp [states, total, zero]
    · have trimmed : count - j < count :=
        (lt_add_of_pos_right _ (pos_iff_ne_zero.mpr zero)).trans_eq (sub_add_self_of_le fitsClock)
      have smaller : cantor 0 (count - j) < cantor (s a) (s b) :=
        cantor_diagonal_lt 0 (count - j) (s a) (s b) (by simpa only [zero_add, count] using trimmed)
      have enough : cantor 0 (count - j) ≤ total := le_trans (le_of_lt smaller) (by simp [total])
      simpa only [states, ite_eq_right zero, ao.symm, bo.symm, ab.symm, ite_true, ite_false] using sub_add_self_of_le enough
  have cycle (j : V) (more : j < count) (here : AtRegisters start reserve entry (states j)) :
      AtRegisters start reserve entry (states (j + 1)) := by
    let remaining := count - (j + 1)
    let before := states j
    let debit := putRegister (fill before) a remaining
    let shifted := putRegister (putRegister debit a 0) b (debit b + debit a)
    have value : count - j = remaining + 1 := by
      simpa only [remaining, add_zero, zero_add] using (sub_succ_add_succ more (0 : V)).symm
    have positive : fill before a = remaining + 1 := by simpa [fill, before, putRegister, ab, ao, sum j] using value
    have fillRun : AtRegisters start reserve test (fill before) := here.duplicate gather ab.symm bo ao nonempty fitsTest
    have spent : AtRegisters start reserve move debit := fillRun.decrement_positive guard nonempty fitsMove positive
    have moved : AtRegisters start reserve credit shifted := spent.transfer rotate ab nonempty (decoded_site_fits bump.1)
    have returned := (moved.increment bump nonempty (decoded_site_fits again.1)).jump again fitsEntry
    have oldTotal := conservation j (le_of_lt more)
    have pairValue : cantor (before a) (before b) = before b + 1 + cantor 0 remaining :=
      cantor_descend ((sum j).trans value)
    change before out + cantor (before a) (before b) = total at oldTotal
    rw [pairValue] at oldTotal
    have residual : total - cantor 0 remaining = before out + before b + 1 := by
      apply sub_remove_left
      rw [← oldTotal]
      ac_rfl
    have nonzero : j + 1 ≠ 0 := by simp
    have shiftedA : shifted a = 0 := by simp [shifted, putRegister, ab]
    have shiftedB : shifted b = remaining := by
      simp [shifted, debit, fill, putRegister, ab, ab.symm, ao, bo]
    have shiftedOut : shifted out = before out + before b := by
      simp [shifted, debit, fill, putRegister, ao.symm, bo.symm]
    have exactRegisters : putRegister shifted out (shifted out + 1) = states (j + 1) := by
      funext i
      by_cases ia : i = a
      · subst i
        simp [putRegister, states, nonzero, ao, shiftedA]
      by_cases ib : i = b
      · subst i
        simp [putRegister, states, nonzero, ab.symm, bo, shiftedB, remaining]
      by_cases io : i = out
      · subst i
        simp [putRegister, states, nonzero, ao.symm, bo.symm, shiftedOut, residual, remaining]
      have beforeSame : before i = s i := unchanged j i ia ib io
      simp [putRegister, shifted, debit, fill, states, ia, ib, io, beforeSame, nonzero]
    exact exactRegisters ▸ returned
  have arrived := AtRegisters.repeat_at (limit := count) states graphs (initial.symm ▸ h) cycle _ (le_refl _)
  let final := states count
  have sumZero : final a + final b = 0 := by rw [sum count, Arithmetic.sub_self]
  have aZero : final a = 0 := (add_eq_zero.mp sumZero).1
  have bZero : final b = 0 := (add_eq_zero.mp sumZero).2
  have outTotal : final out = total := by
    have invariant : final out + cantor (final a) (final b) = total := conservation count (le_refl _)
    simpa only [aZero, bZero, cantor_zero, add_zero] using invariant
  have collected : AtRegisters start reserve test (fill final) := arrived.duplicate gather ab.symm bo ao nonempty fitsTest
  have atZero : fill final a = 0 := by simp [fill, putRegister, ab, ao, aZero, bZero]
  have output : fill final = modelPaired a b out s := by
    funext i
    by_cases ia : i = a
    · subst i
      simp [fill, modelPaired, putRegister, ao, ab, aZero, bZero]
    by_cases ib : i = b
    · subst i
      simp [fill, modelPaired, putRegister, bo, ab.symm]
    by_cases io : i = out
    · subst i
      simp [fill, modelPaired, putRegister, outTotal, bZero, total]
    have finalSame : final i = s i := unchanged count i ia ib io
    simp [fill, modelPaired, putRegister, ia, ib, io, finalSame]
  exact output ▸ collected.decrement_zero guard nonempty fits atZero

end PalomarI0469.ArithmeticMachine
