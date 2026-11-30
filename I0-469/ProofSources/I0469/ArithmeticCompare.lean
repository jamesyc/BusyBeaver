module
public import I0469.ArithmeticRegisterLoops
public import I0469.NativeCompare

@[expose] public section
namespace PalomarI0469.ArithmeticMachine

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open I0451.Runtime (putRegister putRegister_read putRegister_overwrite)
open NativeControl (Site)

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

def compareClear (x y : Fin 9) (r : Fin 9 → V) : Fin 9 → V := putRegister (putRegister r x 0) y 0

/-- The paired decrements run until the smaller counter runs out. The
literal marker branch distinguishes the case where the right counter
runs out first, and each result clears both counters. -/
theorem AtRegisters.compare {start : V} {reserve : List V} {r : Fin 9 → V} {entry yes no : Site} {x y : Fin 9}
    (h : AtRegisters start reserve entry r) (layout : NativeControl.Compare entry yes no x y)
    (distinct : x ≠ y) (nonempty : reserve ≠ []) (yesFits : yes.length ≤ 131) (noFits : no.length ≤ 131) :
    AtRegisters start reserve (if r x = r y then yes else no) (compareClear x y r) := by
  obtain ⟨testY, back, _, marker, drainX, guard, drainY, miss, _, left, right, backRow, bump,
    drainLeft, testGuard, drainRight, missRow⟩ := layout.rows
  let states (n : V) := putRegister (putRegister r x (r x - n)) y (r y - n)
  have startState : states 0 = r := by simp [states, Arithmetic.sub_zero, putRegister_read]
  have graphs (i : Fin 9) : 𝚺ᴬ₁-Function₁[V] (fun n => states n i) := by
    by_cases isX : i = x <;> by_cases isY : i = y <;>
      simp only [states, putRegister, isX, isY, ite_true, ite_false] <;> definability
  have move (n : V) (earlier : n < min (r x) (r y)) (here : AtRegisters start reserve entry (states n)) :
      AtRegisters start reserve entry (states (n + 1)) := by
    let debited := putRegister (states n) x (r x - (n + 1))
    have leftPos : states n x = (r x - (n + 1)) + 1 := by
      simpa [states, putRegister, distinct] using (sub_succ_add_succ (lt_of_lt_of_le earlier (min_le_left _ _)) (0 : V)).symm
    have rightPos : debited y = (r y - (n + 1)) + 1 := by
      simpa [debited, states, putRegister, distinct.symm] using
        (sub_succ_add_succ (lt_of_lt_of_le earlier (min_le_right _ _)) (0 : V)).symm
    have first : AtRegisters start reserve testY debited := here.decrement_positive left nonempty (decoded_site_fits right.1) leftPos
    have second := first.decrement_positive right nonempty (decoded_site_fits backRow.1) rightPos
    have update : putRegister debited y (r y - (n + 1)) = states (n + 1) := by
      funext i
      by_cases isX : i = x <;> by_cases isY : i = y <;> simp_all [debited, states, putRegister]
    exact update ▸ second.jump backRow (decoded_site_fits left.1)
  have atLimit := AtRegisters.repeat_at states graphs (startState.symm ▸ h) move _ (le_refl _)
  have cleared (n : V) : compareClear x y (states n) = compareClear x y r := by
    funext i
    by_cases isX : i = x <;> by_cases isY : i = y <;> simp_all [compareClear, states, putRegister]
  have endGuard (s : Fin 9 → V) (here : AtRegisters start reserve guard s) (xZero : s x = 0) :
      AtRegisters start reserve (if s y = 0 then yes else no) (compareClear x y s) := by
    have zeroLeft : putRegister s x 0 = s := by simpa only [xZero] using putRegister_read s x
    by_cases yZero : s y = 0
    · have out := here.decrement_zero testGuard nonempty yesFits yZero
      have clean : compareClear x y s = s := by
        unfold compareClear
        rw [zeroLeft]
        simpa only [yZero] using putRegister_read s y
      simpa only [yZero, if_true, clean] using out
    · obtain ⟨n, positive⟩ := eq_succ_of_pos (pos_iff_ne_zero.mpr yZero)
      have spent := here.decrement_positive testGuard nonempty (drain_entry_fits drainRight) positive
      have out := (spent.drain drainRight nonempty (decoded_site_fits missRow.1)).jump missRow noFits
      simpa only [compareClear, zeroLeft, putRegister_overwrite, if_neg yZero] using out
  by_cases order : r x ≤ r y
  · rw [min_eq_left order] at atLimit
    have xZero : states (r x) x = 0 := by simp [states, putRegister, distinct]
    have moved := atLimit.decrement_zero left nonempty (decoded_site_fits testGuard.1) xZero
    have equality : states (r x) y = 0 ↔ r x = r y := by
      simp only [states, I0451.Runtime.putRegister_at, sub_eq_zero_iff_le]
      exact ⟨fun le => le_antisymm order le, fun same => same ▸ le_refl _⟩
    simpa only [cleared, equality] using endGuard _ moved xZero
  · have leftMore : r y < r x := lt_of_not_ge order
    rw [min_eq_right (le_of_lt leftMore)] at atLimit
    let s := states (r y)
    have xPos : 0 < s x := by
      change 0 < (states (r y)) x
      simp only [states, putRegister, distinct, ite_false, ite_true]
      exact pos_iff_ne_zero.mpr (fun eq => order (sub_eq_zero_iff_le.mp eq))
    have yZero : s y = 0 := by simp [s, states]
    obtain ⟨n, positive⟩ := eq_succ_of_pos xPos
    let spent := putRegister s x n
    have spentY : spent y = 0 := by simp [spent, putRegister, distinct.symm, yZero]
    have first : AtRegisters start reserve testY spent := atLimit.decrement_positive left nonempty (decoded_site_fits right.1) positive
    have marked := first.decrement_zero right nonempty (decoded_site_fits bump.1) spentY
    let flagged := putRegister spent y (spent y + 1)
    let final := putRegister flagged x 0
    have gotMark : AtRegisters start reserve drainX flagged := marked.increment bump nonempty (drain_entry_fits drainLeft)
    have passed : AtRegisters start reserve guard final := gotMark.drain drainLeft nonempty (decoded_site_fits testGuard.1)
    have xZero : final x = 0 := by simp [final]
    have yPositive : final y ≠ 0 := by simp [final, flagged, putRegister, distinct.symm, spentY]
    have same : compareClear x y final = compareClear x y r := by
      rw [← cleared (r y)]
      funext i
      by_cases isX : i = x <;> by_cases isY : i = y <;>
        simp_all [compareClear, final, flagged, spent, s, putRegister]
    simpa only [if_neg yPositive, if_neg (ne_of_gt leftMore), same] using endGuard final passed xZero

noncomputable def discardRegisters (x y : Fin 9) (r : Fin 9 → V) : Fin 9 → V :=
  if r x = r y then putRegister (compareClear x y r) 1 0 else compareClear x y r

theorem AtRegisters.discard {start : V} {reserve : List V} {r : Fin 9 → V} {entry exit : Site} {x y : Fin 9}
    (h : AtRegisters start reserve entry r) (route : NativeControl.discardEnd entry x y = some exit)
    (distinct : x ≠ y) (nonempty : reserve ≠ []) (fits : exit.length ≤ 131) :
    AtRegisters start reserve exit (discardRegisters x y r) := by
  unfold NativeControl.discardEnd at route
  obtain ⟨⟨yes, no⟩, choice, more⟩ := Option.bind_eq_some_iff.mp route
  obtain ⟨erased, drained, equal⟩ := Option.bind_eq_some_iff.mp more
  by_cases same : erased = no
  · subst erased
    have next : no = exit := by simpa using equal
    subst no
    have drain := NativeResolver.drain_sound drained
    have compared := h.compare (NativeControl.comparison_sound choice) distinct nonempty (drain_entry_fits drain) fits
    by_cases matchCode : r x = r y
    · rw [if_pos matchCode] at compared
      simpa only [discardRegisters, if_pos matchCode] using compared.drain drain nonempty fits
    · simpa only [discardRegisters, if_neg matchCode] using compared
  · simp [same] at equal

end PalomarI0469.ArithmeticMachine
