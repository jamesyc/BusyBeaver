module
public import I0469.ArithmeticCommandEntry
public import I0451.ArithmeticPackedCommands

@[expose] public section
namespace PalomarI0469.ArithmeticMachine

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open I0451.Arithmetization (modelSearchRegisters boundaryRegisters cantorLeft cantorRight)
open I0451.Runtime (putRegister)
open I0451.Logic (ProofStore)
open NativeDispatch (Handler)

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

abbrev AtCommand (reserve : List V) (next queue : V) (s : ProofStore V) : Prop :=
  AtRegisters (0 : V) reserve (Seed.site .fresh) (modelSearchRegisters next queue s)

private theorem register_cases (i : Fin 9) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 :=
  (by decide +kernel : ∀ j : Fin 9, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8) i

theorem first_command : AtCommand ((initialBank.take 192).map fun n : Nat => (n : V))
    (4 : V) 0 (⟨0, 0, 1, 0⟩ : ProofStore V) := by
  have layout : (fun i => ((![4, 0, 0, 0, 1, 0, 0, 0, 0] : Fin 9 → Nat) i : V)) =
      modelSearchRegisters (4 : V) 0 (⟨0, 0, 1, 0⟩ : ProofStore V) := by
    funext i
    rcases register_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [modelSearchRegisters, boundaryRegisters]
  rw [AtCommand, ← layout]
  exact model_first_fresh_registers

noncomputable def commandPacket (next queue : V) : V := if queue = 0 then next else queue - 1

noncomputable def followingCandidate (next queue : V) : V := if queue = 0 then next + 1 else next

private theorem seed_fields (next queue : V) (s : ProofStore V) :
    seedRegisters (modelSearchRegisters next queue s) =
      modelSearchRegisters (followingCandidate next queue) (commandPacket next queue) s := by
  funext i
  by_cases empty : queue = 0 <;> rcases register_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [modelSearchRegisters, boundaryRegisters, seedRegisters, commandPacket, followingCandidate, putRegister, empty]

private theorem read_fields (next packet : V) (s : ProofStore V) :
    readRegisters .operand (readRegisters .selector (modelSearchRegisters next packet s)) =
      putRegister (modelSearchRegisters next (cantorRight (cantorRight packet))
        {s with operand := s.operand + cantorLeft (cantorRight packet)}) 3 (cantorLeft packet) := by
  funext i
  rcases register_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [modelSearchRegisters, boundaryRegisters, readRegisters, NativeReader.Reader.source,
      NativeReader.Reader.destination, putRegister]

/-- At a fresh boundary, the arithmetic packet fields agree with the
registers at the selected literal handler, including additive operand load. -/
theorem AtCommand.decode {reserve : List V} {next queue : V} {s : ProofStore V}
    (h : AtCommand reserve next queue s) (nonempty : reserve ≠ []) :
    let packet := commandPacket next queue
    let selector := cantorLeft packet
    let rest := cantorRight packet
    AtRegisters (0 : V) reserve (selectSite Handler.ax.site dispatchAlternatives selector)
      (putRegister (modelSearchRegisters (followingCandidate next queue) (cantorRight rest)
        {s with operand := s.operand + cantorLeft rest}) 3 (selector - 4)) := by
  have command := AtRegisters.command_entry h nonempty rfl rfl
  dsimp only at command ⊢
  rw [seed_fields, read_fields] at command
  simpa only [I0451.Runtime.putRegister_at, I0451.Runtime.putRegister_overwrite] using command

end PalomarI0469.ArithmeticMachine
