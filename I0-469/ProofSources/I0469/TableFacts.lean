module
public import I0469.Literal

@[expose] public section
namespace PalomarI0469

set_option maxRecDepth 10000

theorem table_total (q : Nat) (b : Bool) :
    (machine q b).isSome = true ↔ q < 469 := by
  by_cases h : q < 469 <;> simp [machine, workingStates, h]

theorem table_target (q : Nat) (b : Bool) :
    (machine q b).all (fun row => row.2.2 ≤ 469) = true := by
  have finite : ∀ i : Fin 469, ∀ bit : Bool,
      (machine i bit).all (fun row => row.2.2 ≤ 469) = true := by decide +kernel
  by_cases h : q < 469
  · exact finite ⟨q, h⟩ b
  · simp [machine, workingStates, h]

theorem halt_edge (q : Nat) (b : Bool) :
    (machine q b).any (fun row => row.2.2 == 469) = true ↔ q = 145 ∧ b = true := by
  have finite : ∀ i : Fin 469, ∀ bit : Bool,
      (machine i bit).any (fun row => row.2.2 == 469) = true ↔ i.val = 145 ∧ bit = true := by
    decide +kernel
  by_cases h : q < 469
  · exact finite ⟨q, h⟩ b
  · have hhalt : q ≠ 145 := by omega
    simp [machine, workingStates, h, hhalt]

end PalomarI0469
