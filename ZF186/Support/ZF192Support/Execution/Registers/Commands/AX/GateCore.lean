module
public import ZF192Support.Execution.Registers.Arithmetic.Compare
public import ZF192Support.Execution.Registers.Arithmetic.ClearT
public import ZF192Support.Machine.RegisterProgram.CommandLayout

@[expose] public section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

namespace ZF192Support.NativeAXGate
open ZF192Support.NativeSource RegisterMachine.Source.CommandLayout
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

noncomputable def frame (n l w t a d h x y : M) : Nat → M := fun j =>
  if j=0 then w else if j=1 then l else if j=2 then t else if j=3 then d else
    if j=4 then a else if j=5 then y else if j=6 then n else if j=7 then h else x

def cfg (pc n l w t a d h x y : M) : State M :=
  ⟨pc, ![w, l, t, d, a, y, n, h, x]⟩

/-- Both gate comparisons discard the two operands and clear the formula
only on a match. The equal branch runs the two-row clear loop. -/
private theorem compareAndClear {base : Nat}
    (guard : NativeCompare.Bound base (base + 12))
    (clear : NativeClearT.Bound (base + 10)) (n l w t a d h x y : M) :
    nativeReaches (cfg (base : M) n l w t a d h x y)
      (cfg ((base + 12 : Nat) : M) n l w (if h = x then 0 else t) a d 0 0 y) := by
  by_cases equal : h = x
  · rw [if_pos equal]
    have compared := NativeCompare.native_guard_equal guard (frame n l w t a d h x y) h x equal
    have cleared := NativeClearT.clear clear (frame n l w t a d 0 0 y) t
    exact nativeReaches_trans (by simpa [frame, cfg, NativeCompare.guardState] using compared)
      (by simpa [frame, cfg, NativeClearT.cfg, Nat.add_assoc] using cleared)
  · rw [if_neg equal]
    simpa [frame, cfg, NativeCompare.guardState] using
      NativeCompare.native_guard_unequal guard (frame n l w t a d h x y) h x equal

theorem checkHead (n l w t a d h x y : M) :
    nativeReaches (cfg (axCompareHead : M) n l w t a d h x y)
      (cfg (axLoadScratch : M) n l w (if h = x then 0 else t) a d 0 0 y) :=
  compareAndClear (base := axCompareHead)
    (by constructor <;> decide +kernel) (by constructor <;> decide +kernel) n l w t a d h x y

theorem checkOffset (n l w t a d h x y : M) :
    nativeReaches (cfg (axCompareOffset : M) n l w t a d h x y)
      (cfg (axReturn : M) n l w (if h = x then 0 else t) a d 0 0 y) :=
  compareAndClear (base := axCompareOffset)
    (by constructor <;> decide +kernel) (by constructor <;> decide +kernel) n l w t a d h x y

end ZF192Support.NativeAXGate
