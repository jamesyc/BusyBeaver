module
public import I0469.ArithmeticLeaves
public import I0469.SeedInterpreter
public import I0451.RegisterView
public import I0451.DispatchCommands

@[expose] public section
namespace PalomarI0469.ArithmeticMachine

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open I0451.Runtime (tapeRegistersWith putRegister putRegister_read cutRegister cutRegister_exists
  cutRegister_sound cutRegister_write_with cutAddress_sound)
open PalomarI0469.Runtime (issue_word_has_zero)

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

abbrev AtRegisters (start : V) (reserve : List V) (word : List Bool) (regs : Fin 9 → V) : Prop :=
  ModelAt start word (tapeRegistersWith reserve regs)

private theorem bank_shape (reserve : List V) (nonempty : reserve ≠ []) (regs : Fin 9 → V) (i : Fin 9) :
    ∃ (before : List V) (last : V) (after : List V), after.length = i.val ∧
      tapeRegistersWith reserve regs = (before ++ [last]) ++ regs i :: after ∧
      ∀ value, tapeRegistersWith reserve (putRegister regs i value) = (before ++ [last]) ++ value :: after := by
  have larger : i.val + 2 ≤ (tapeRegistersWith reserve regs).length := by
    have reserveSize := List.length_pos_iff.mpr nonempty
    have available := i.isLt
    simp only [tapeRegistersWith, List.length_append, List.length_reverse, List.length_ofFn]
    omega
  obtain ⟨cut, selected⟩ := cutRegister_exists larger
  have write (value : V) : tapeRegistersWith reserve (putRegister regs i value) = (cut.before ++ [cut.last]) ++ value :: cut.after := by
    simpa only [List.append_assoc, List.singleton_append] using (cutRegister_write_with selected value).symm
  have read := write (regs i)
  rw [putRegister_read] at read
  exact ⟨cut.before, cut.last, cut.after, (cutRegister_sound selected).2, read, write⟩

theorem AtRegisters.increment {start : V} {reserve : List V} {regs : Fin 9 → V} {a b : List Bool} {i : Fin 9}
    (h : AtRegisters start reserve a regs) (row : NativeControl.Increment a b i)
    (nonempty : reserve ≠ []) (fits : b.length ≤ 131) :
    AtRegisters start reserve b (putRegister regs i (regs i + 1)) := by
  obtain ⟨before, last, after, rank, read, write⟩ := bank_shape reserve nonempty regs i
  obtain ⟨n, ns, front⟩ := List.exists_cons_of_ne_nil (show before ++ [last] ≠ [] by simp)
  rw [front] at read write
  change ModelAt start a (tapeRegistersWith reserve regs) at h
  rw [read] at h
  change ModelAt start b (tapeRegistersWith reserve (putRegister regs i (regs i + 1)))
  rw [write]
  exact ModelAt.increment h row rank fits

theorem AtRegisters.decrement_positive {start value : V} {reserve : List V} {regs : Fin 9 → V}
    {a b c : List Bool} {i : Fin 9} (h : AtRegisters start reserve a regs) (row : NativeControl.Decrement a b c i)
    (nonempty : reserve ≠ []) (fits : b.length ≤ 131) (positive : regs i = value + 1) :
    AtRegisters start reserve b (putRegister regs i value) := by
  obtain ⟨before, last, after, rank, read, write⟩ := bank_shape reserve nonempty regs i
  obtain ⟨n, ns, front⟩ := List.exists_cons_of_ne_nil (show before ++ [last] ≠ [] by simp)
  rw [front, positive] at read
  rw [front] at write
  change ModelAt start a (tapeRegistersWith reserve regs) at h
  rw [read] at h
  change ModelAt start b (tapeRegistersWith reserve (putRegister regs i value))
  rw [write]
  exact ModelAt.decrement_positive h row rank fits

theorem AtRegisters.decrement_zero {start : V} {reserve : List V} {regs : Fin 9 → V} {a b c : List Bool}
    {i : Fin 9} (h : AtRegisters start reserve a regs) (row : NativeControl.Decrement a b c i)
    (nonempty : reserve ≠ []) (fits : c.length ≤ 131) (zero : regs i = 0) : AtRegisters start reserve c regs := by
  obtain ⟨before, last, after, rank, read, _⟩ := bank_shape reserve nonempty regs i
  have found : false ∈ a.reverse := List.mem_reverse.mpr (issue_word_has_zero .dec i.isLt (path_of_decode row.1))
  obtain ⟨n, rest, cut⟩ := I0451.Decoder.cutAddress_exists (List.count_pos_iff.mpr found)
  rw [zero] at read
  change ModelAt start a (tapeRegistersWith reserve regs) at h
  change ModelAt start c (tapeRegistersWith reserve regs)
  rw [read] at h ⊢
  exact ModelAt.decrement_zero h row rank fits (cutAddress_sound cut)

theorem AtRegisters.jump {start : V} {reserve : List V} {regs : Fin 9 → V} {a b : List Bool} {port : Nat}
    (h : AtRegisters start reserve a regs) (row : NativeControl.Jump a b port) (fits : b.length ≤ 131) :
    AtRegisters start reserve b regs := ModelAt.jump h row fits

theorem model_first_fresh_registers :
    AtRegisters (0 : V) ((initialBank.take 192).map fun n : Nat => (n : V)) (Seed.site .fresh)
      (fun i => ((![4, 0, 0, 0, 1, 0, 0, 0, 0] : Fin 9 → Nat) i : V)) := by
  have bank : freshBoundary.bank = tapeRegistersWith (initialBank.take 192)
      (![4, 0, 0, 0, 1, 0, 0, 0, 0] : Fin 9 → Nat) := by decide +kernel
  have start := model_boundary_at (V := V)
  rw [bank, tapeRegistersWith, List.map_append, List.map_reverse, List.map_ofFn] at start
  exact ModelAt.relabel start (by decide +kernel) (by decide +kernel)

end PalomarI0469.ArithmeticMachine
