module
public import I0469.ArithmeticMachine
public import I0469.Dispatch
public import I0451.ArithmeticReach

@[expose] public section
namespace PalomarI0469.ArithmeticMachine

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open I0451.Arithmetization
open ArithmeticHalting (table)
open Runtime

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

local notation "Runs" => ModelReaches table

attribute [local irreducible] modelConfig modelFromLeft modelRepeat trace

private theorem onOne (i : Fin 8) :
    machine (dispatchState i.val) true = some (true, false, continueZero) := by decide +revert +kernel

private theorem onZero (i : Fin 7) :
    machine (dispatchState i.val) false = some (false, false, dispatchState (i.val + 1)) := by
  decide +revert +kernel

private theorem scan_word {rev : List Bool} {count : Nat} (bound : count ≤ 7)
    (safe : SafeDispatch count rev) (l r : V) :
    ∃ i : Fin 8, Runs (modelFromLeft (dispatchState count) (modelPack rev l) r)
      (modelFromLeft (dispatchState i.val) l (modelPack rev.reverse r)) := by
  induction rev generalizing count r with
  | nil => exact ⟨⟨count, by omega⟩, ModelReaches.refl table _⟩
  | cons bit rest ih =>
    have edge : machine (dispatchState count) bit = some (bit, false, dispatchState (nextZeroCount count bit)) := by
      cases bit with
      | false => exact onZero ⟨count, by have h := safe.1; simp [nextZeroCount] at h; omega⟩
      | true => exact onOne ⟨count, by omega⟩
    obtain ⟨i, after⟩ := ih safe.1 safe.2 (modelPush bit r)
    refine ⟨i, ?_⟩
    simpa only [modelPack_cons, List.reverse_cons, modelPack_append, modelPack_nil] using
      (ModelReaches.moveLeft (row_transition edge) (modelPack rest l) r).trans after

private theorem blank_prefix (n : Nat) : modelPack (List.replicate n false) (0 : V) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, modelPack_cons, ih, modelPush_false_zero]

private theorem bounce (r : V) :
    Runs (modelFromLeft continueZero 0 (modelPush true r)) (modelConfig root 1 r) := by
  have ran : Window.run machine 16 ⟨continueZero, List.replicate 7 false, [false, true]⟩ =
      some ⟨root, true :: List.replicate 8 false, []⟩ := by decide +kernel
  have start : modelFromLeft continueZero 0 (modelPush true r) =
      modelConfig continueZero 0 (modelPush false (modelPush true r)) := by
    calc
      _ = modelFromLeft continueZero (modelPush false 0) (modelPush true r) := by
        simp only [modelPush_false_zero]
      _ = _ := modelFromLeft_push continueZero false 0 _
  have trace := window_run ran (0 : V) r
  change I0451.Arithmetization.trace table (16 : V)
    (modelConfig continueZero (modelPack (List.replicate 7 false) 0) (modelPush false (modelPush true r))) =
      modelConfig root (modelPush true (modelPack (List.replicate 8 false) 0)) r at trace
  have marker : modelPush true (0 : V) = 1 := by simp [modelPush]
  exact ⟨16, by simpa only [blank_prefix, ← start, marker] using trace⟩

theorem continue_to_root {rev : List Bool} (safe : SafeDispatch 0 rev) (r : V) :
    Runs (modelFromLeft continueZero (modelPack rev 1) r) (modelConfig root 1 (modelPack rev.reverse r)) := by
  obtain ⟨i, scan⟩ := scan_word (by decide : (0 : Nat) ≤ 7) safe (1 : V) r
  have marker : modelPush true (0 : V) = 1 := by simp [modelPush]
  have crossed := ModelReaches.moveLeft (row_transition (onOne i)) (0 : V) (modelPack rev.reverse r)
  rw [marker] at crossed
  exact scan.trans (crossed.trans (bounce _))

theorem append_flag {rev : List Bool} (safe : SafeDispatch 0 rev) (r : V) :
    Runs (modelFromLeft breakZero (modelPush false (modelPack rev 1)) r)
      (modelConfig root 1 (modelPack rev.reverse (modelPush true r))) := by
  have carry : machine breakZero false = some (true, false, continueZero) := by decide +kernel
  exact (ModelReaches.moveLeft (row_transition carry) _ r).trans (continue_to_root safe _)

theorem carry_to_root {rev : List Bool} (safe : SafeDispatch 0 rev) (r : V) :
    Runs (modelFromLeft breakZero (modelPack rev 1) r)
      (modelConfig root 1 (modelPack (addressCarry rev).reverse r)) := by
  have erase : machine breakZero true = some (false, false, breakZero) := by decide +kernel
  have carry : machine breakZero false = some (true, false, continueZero) := by decide +kernel
  induction rev generalizing r with
  | nil =>
    have marker : modelPush true (0 : V) = 1 := by simp [modelPush]
    have step := ModelReaches.moveLeft (row_transition erase) (0 : V) r
    rw [marker] at step
    have write := ModelReaches.moveLeft (row_transition carry) (0 : V) (modelPush false r)
    rw [modelPush_false_zero] at write
    exact step.trans (write.trans (bounce (modelPush false r)))
  | cons bit rest ih =>
    cases bit with
    | false =>
      simpa only [addressCarry, List.reverse_cons, modelPack_append, modelPack_cons, modelPack_nil] using
        append_flag safe.tail r
    | true =>
      simpa only [addressCarry, List.reverse_cons, modelPack_append, modelPack_cons, modelPack_nil] using
        (ModelReaches.moveLeft (row_transition erase) (modelPack rest 1) r).trans
          (ih safe.tail (modelPush false r))

theorem carry_after_flags {rev : List Bool} (safe : SafeDispatch 0 rev) (flags r : V) :
    Runs (modelFromLeft breakZero (modelRepeat true flags (modelPack rev 1)) r)
      (modelConfig root 1 (modelPack (addressCarry rev).reverse (modelRepeat false flags r))) := by
  have erase : machine breakZero true = some (false, false, breakZero) := by decide +kernel
  exact (ModelReaches.scanLeft (row_transition erase) flags (modelPack rev 1) r).trans
    (carry_to_root safe (modelRepeat false flags r))

theorem skip_zero_and_carry {rev : List Bool} (safe : SafeDispatch 0 rev) (ones r : V) :
    Runs (modelFromLeft breakOne (modelRepeat true ones (modelPush false (modelPack rev 1))) r)
      (modelConfig root 1 (modelPack (addressCarry rev).reverse (modelPush false (modelRepeat false ones r)))) := by
  have scan : machine breakOne true = some (false, false, breakOne) := by decide +kernel
  have turn : machine breakOne false = some (false, false, breakZero) := by decide +kernel
  exact (ModelReaches.scanLeft (row_transition scan) ones _ r).trans
    ((ModelReaches.moveLeft (row_transition turn) _ _).trans (carry_to_root safe _))

theorem skip_one_to_root {rev : List Bool} (safe : SafeDispatch 0 rev) (zeros r : V) :
    Runs (modelFromLeft continueOne (modelRepeat false zeros (modelPush true (modelPack rev 1))) r)
      (modelConfig root 1 (modelPack rev.reverse (modelPush false (modelRepeat false zeros r)))) := by
  have scan : machine continueOne false = some (false, false, continueOne) := by decide +kernel
  have turn : machine continueOne true = some (false, false, continueZero) := by decide +kernel
  exact (ModelReaches.scanLeft (row_transition scan) zeros _ r).trans
    ((ModelReaches.moveLeft (row_transition turn) _ _).trans (continue_to_root safe _))

end PalomarI0469.ArithmeticMachine
