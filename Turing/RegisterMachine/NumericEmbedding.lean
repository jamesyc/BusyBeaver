module
public import Turing.RegisterMachine.Renaming
@[expose] public section

namespace Turing.RegisterMachine.NumericEmbedding

variable {registers labels : Nat}

/-- Read every register outside the finite frame as zero. -/
def extendRegisters (r : Fin registers → Nat) : Nat → Nat :=
  fun i => if h : i < registers then r ⟨i,h⟩ else 0

def embedState (s : Turing.RegisterMachine.State (Fin registers) (Fin labels)) : State Nat Nat :=
  ⟨s.pc.val, extendRegisters s.regs⟩

theorem extend_write (rs : Fin registers → Nat) (r : Fin registers) (v : Nat) :
    extendRegisters (Store.set rs r v) = Store.set (extendRegisters rs) r.val v := by
  funext i
  by_cases h : i < registers
  · simp only [extendRegisters, h, ↓reduceDIte, Store.set, Fin.ext_iff]
  · have different : i ≠ r.val := by have := r.isLt; omega
    simp only [extendRegisters, h, ↓reduceDIte, Store.set, different, ↓reduceIte]

theorem extend_read (rs : Fin registers → Nat) (r : Fin registers) : extendRegisters rs r.val = rs r := by
  simp only [extendRegisters, r.isLt, ↓reduceDIte]

variable {source : Program (Fin registers) (Fin labels)} {target : Program Nat Nat}

/-- Only instructions at valid source labels need to agree. -/
theorem embed_step (agree : ∀ q : Fin labels, target q.val = (source q).map Fin.val Fin.val)
    (s : State (Fin registers) (Fin labels)) :
    (Turing.RegisterMachine.step source s).map embedState =
      Turing.RegisterMachine.step target (embedState s) := by
  simp only [step, embedState, agree]
  cases ins : source s.pc with
  | inc r next => simp [Turing.RegisterMachine.Instruction.map, embedState, extend_write, extend_read]
  | decNZ r zero positive =>
    cases h : s.regs r <;>
      simp [Turing.RegisterMachine.Instruction.map, embedState, extend_write, extend_read, h]
  | jmp next => rfl
  | halt => rfl

theorem embed_halting_iff (agree : ∀ q : Fin labels, target q.val = (source q).map Fin.val Fin.val)
    (s : State (Fin registers) (Fin labels)) :
    Turing.PartialRun.Halts (step source) s ↔ Turing.PartialRun.Halts (step target) (embedState s) :=
  Turing.PartialRun.halts_map_iff embedState (embed_step agree) s

end Turing.RegisterMachine.NumericEmbedding
