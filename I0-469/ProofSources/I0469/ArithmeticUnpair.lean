module
public import I0469.ArithmeticRegisterLoops
public import I0469.NativeReader
public import I0451.ArithmeticUnpair

@[expose] public section
namespace PalomarI0469.ArithmeticMachine

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open I0451.Arithmetization (writeUnpaired cantor cantorLeft cantorRight cantor_encode_decode cantor_next cantor_wrap)
open I0451.Runtime (putRegister putRegister_at putRegister_other scratchOne scratchTwo)
open NativeControl (atSite Site)

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem transfer_entry_fits {a b : Site} {src dst : Fin 9} (shift : NativeControl.Transfer a b src dst) :
    a.length ≤ 131 := by
  obtain ⟨_, _, _, debit, _, _⟩ := shift.rows
  exact decoded_site_fits debit.1

private theorem add_scratch {start : V} {reserve : List V} {s : Fin 9 → V} {stem : Site} {src : Fin 9}
    (h : AtRegisters start reserve (atSite stem "00100") s) (rows : NativeReader.Split stem src)
    (nonempty : reserve ≠ []) : AtRegisters start reserve (atSite stem "0011")
      (writeUnpaired s (cantor (s 6) (s 7) + 1)) := by
  let increased := putRegister s 7 (s 7 + 1)
  have bump : AtRegisters start reserve (atSite stem "0010100") increased :=
    h.increment rows.incSecond nonempty (decoded_site_fits rows.testFirst.1)
  have first : increased 6 = s 6 := putRegister_other _ (by decide) _
  have fits := decoded_site_fits rows.repeatLoop.1
  by_cases zero : s 6 = 0
  · let shifted := putRegister (putRegister increased 7 0) 6 (increased 6 + increased 7)
    have ready := bump.decrement_zero rows.testFirst nonempty (transfer_entry_fits rows.wrap) (first.trans zero)
    have done : AtRegisters start reserve (atSite stem "0011") shifted := ready.transfer rows.wrap (by decide) nonempty fits
    have value : cantor (s 6) (s 7) + 1 = cantor (s 7 + 1) 0 := by rw [zero, cantor_wrap]
    have correct : shifted = writeUnpaired s (cantor (s 7 + 1) 0) := by
      funext i
      by_cases one : i = 6 <;> by_cases two : i = 7 <;>
        simp_all [shifted, increased, putRegister, writeUnpaired, scratchOne, scratchTwo]
    rw [value, ← correct]
    exact done
  · obtain ⟨left, positive⟩ := eq_succ_of_pos (pos_iff_ne_zero.mpr zero)
    have spent := bump.decrement_positive rows.testFirst nonempty (decoded_site_fits rows.keepSecond.1) (first.trans positive)
    have done := spent.jump rows.keepSecond fits
    have value : cantor (s 6) (s 7) + 1 = cantor left (s 7 + 1) := by rw [positive, cantor_next]
    have correct : putRegister increased 6 left = writeUnpaired s (cantor left (s 7 + 1)) := by
      funext i
      by_cases one : i = 6 <;> by_cases two : i = 7 <;>
        simp_all [increased, putRegister, writeUnpaired, scratchOne, scratchTwo]
    rw [value, ← correct]
    exact done

/-- The literal decoder consumes the source counter and advances the
two scratch coordinates by that many Cantor positions. -/
theorem AtRegisters.unpair {start : V} {reserve : List V} {s : Fin 9 → V} {stem : Site} {src : Fin 9}
    (h : AtRegisters start reserve (atSite stem "000") s) (rows : NativeReader.Split stem src)
    (s6 : src ≠ 6) (s7 : src ≠ 7) (nonempty : reserve ≠ []) (fits : (atSite stem "010").length ≤ 131) :
    AtRegisters start reserve (atSite stem "010") (writeUnpaired (putRegister s src 0) (cantor (s 6) (s 7) + s src)) := by
  let code := cantor (s 6) (s 7)
  let states (j : V) := writeUnpaired (putRegister s src (s src - j)) (code + j)
  have initial : states 0 = s := by
    funext i
    by_cases one : i = 6 <;> by_cases two : i = 7 <;> by_cases source : i = src <;>
      simp_all [states, code, putRegister, writeUnpaired, scratchOne, scratchTwo]
  have graphs (i : Fin 9) : 𝚺ᴬ₁-Function₁[V] (fun j => states j i) := by
    by_cases one : i = 6 <;> by_cases two : i = 7 <;> by_cases source : i = src <;>
      simp only [states, writeUnpaired, putRegister, scratchOne, scratchTwo, one, two, source, ite_true, ite_false] <;>
      definability
  have source (j : V) : states j src = s src - j := by
    simp [states, writeUnpaired, putRegister, scratchOne, scratchTwo, s6, s7]
  have round (j : V) (earlier : j < s src) (here : AtRegisters start reserve (atSite stem "000") (states j)) :
      AtRegisters start reserve (atSite stem "000") (states (j + 1)) := by
    let current := putRegister (states j) src (s src - (j + 1))
    have positive : states j src = (s src - (j + 1)) + 1 := by
      simpa only [source, zero_add, add_zero] using (sub_succ_add_succ earlier (0 : V)).symm
    have spend : AtRegisters start reserve (atSite stem "00100") current :=
      here.decrement_positive rows.take nonempty (decoded_site_fits rows.incSecond.1) positive
    have first : current 6 = cantorLeft (code + j) := by
      simp [current, states, writeUnpaired, putRegister, scratchOne, scratchTwo, s6.symm]
    have second : current 7 = cantorRight (code + j) := by
      simp [current, states, writeUnpaired, putRegister, scratchOne, scratchTwo, s7.symm]
    have pair : cantor (current 6) (current 7) = code + j := by
      rw [first, second]
      exact cantor_encode_decode _
    have endCycle := (add_scratch spend rows nonempty).jump rows.repeatLoop (decoded_site_fits rows.take.1)
    rw [pair, add_assoc] at endCycle
    have updated : writeUnpaired current (code + (j + 1)) = states (j + 1) := by
      funext i
      by_cases one : i = 6 <;> by_cases two : i = 7 <;> by_cases selected : i = src <;>
        simp_all [current, states, writeUnpaired, putRegister, scratchOne, scratchTwo]
    exact updated ▸ endCycle
  have finished := AtRegisters.repeat_at (limit := s src) states graphs (initial.symm ▸ h) round _ (le_refl _)
  have zero : states (s src) src = 0 := by rw [source, Arithmetic.sub_self]
  simpa only [states, Arithmetic.sub_self, code] using finished.decrement_zero rows.take nonempty fits zero

noncomputable def readRegisters (reader : NativeReader.Reader) (r : Fin 9 → V) : Fin 9 → V :=
  putRegister (putRegister r reader.source (cantorRight (r reader.source))) reader.destination
    (r reader.destination + cantorLeft (r reader.source))

theorem AtRegisters.read {start : V} {reserve : List V} {r : Fin 9 → V} (reader : NativeReader.Reader)
    (h : AtRegisters start reserve reader.entry r) (nonempty : reserve ≠ [])
    (first : r 6 = 0) (second : r 7 = 0) : AtRegisters start reserve reader.exit (readRegisters reader r) := by
  have chosen : NativeReader.Split reader.stem reader.source := by
    apply NativeReader.Split.ofCheck
    cases reader <;> decide +kernel
  have restore : NativeControl.Transfer (atSite reader.stem "010") (atSite reader.stem "10") 7 reader.source := by
    refine ⟨atSite reader.stem "0110", atSite reader.stem "0111", PalomarI0469.Runtime.continueOne, ?_, ?_, ?_⟩ <;>
      cases reader <;> decide +kernel
  have emit : NativeControl.Transfer (atSite reader.stem "10") reader.exit 6 reader.destination := by
    refine ⟨atSite reader.stem "110", atSite reader.stem "111", PalomarI0469.Runtime.continueOne, ?_, ?_, ?_⟩ <;>
      cases reader <;> decide +kernel
  have distinct6 : reader.source ≠ 6 := by cases reader <;> decide
  have distinct7 : (7 : Fin 9) ≠ reader.source := by cases reader <;> decide
  have output6 : (6 : Fin 9) ≠ reader.destination := by cases reader <;> decide
  have exitFits : reader.exit.length ≤ 131 := by cases reader <;> decide +kernel
  let unpacked := writeUnpaired (putRegister r reader.source 0) (r reader.source)
  have unpacking : AtRegisters start reserve (atSite reader.stem "010") unpacked := by
    simpa only [unpacked, first, second, I0451.Arithmetization.cantor_zero, zero_add] using
      h.unpair chosen distinct6 distinct7.symm nonempty (transfer_entry_fits restore)
  let restored := putRegister (putRegister unpacked 7 0) reader.source (unpacked reader.source + unpacked 7)
  have previous : AtRegisters start reserve (atSite reader.stem "10") restored :=
    unpacking.transfer restore distinct7 nonempty (transfer_entry_fits emit)
  have final := previous.transfer emit output6 nonempty exitFits
  have registers : putRegister (putRegister restored 6 0) reader.destination
      (restored reader.destination + restored 6) = readRegisters reader r := by
    funext i
    by_cases source : i = reader.source <;> by_cases atSix : i = 6 <;> by_cases atSeven : i = 7 <;>
      cases reader <;> simp_all [readRegisters, restored, unpacked, writeUnpaired, scratchOne, scratchTwo, putRegister,
        NativeReader.Reader.source, NativeReader.Reader.destination]
  exact registers ▸ final

theorem AtRegisters.read_both {start : V} {reserve : List V} {r : Fin 9 → V}
    (h : AtRegisters start reserve NativeReader.Reader.selector.entry r) (nonempty : reserve ≠ [])
    (first : r 6 = 0) (second : r 7 = 0) :
    AtRegisters start reserve NativeReader.Reader.operand.exit (readRegisters .operand (readRegisters .selector r)) := by
  let mid := readRegisters .selector r
  have decoded := h.read .selector nonempty first second
  have ready : AtRegisters start reserve NativeReader.Reader.operand.entry mid :=
    ModelAt.relabel decoded (by decide +kernel) (by decide +kernel)
  have left : mid 6 = 0 := by simpa [mid, readRegisters, NativeReader.Reader.source, NativeReader.Reader.destination, putRegister] using first
  have right : mid 7 = 0 := by simpa [mid, readRegisters, NativeReader.Reader.source, NativeReader.Reader.destination, putRegister] using second
  exact ready.read .operand nonempty left right

end PalomarI0469.ArithmeticMachine
