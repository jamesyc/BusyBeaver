module
public import I0469.NativeDispatch
public import I0469.NativeEmit

@[expose] public section
namespace PalomarI0469.NativeDrop
open NativeControl NativeStack NativeDispatch NativeEmit PalomarI0469.Runtime

set_option maxRecDepth 10000

/-- DROP saves the current formula on the WFF stack, copies the existing
cache to the accumulator, and returns to the fresh-command site. -/
theorem run {reserve : List Nat} (nonempty : reserve ≠ []) (r : Registers)
    (scratch₁ : r 6 = 0) (scratch₂ : r 7 = 0) :
    Advances reserve Handler.drop.site r (Seed.site .fresh) (emitted 5 r) := by
  have start : tapeCode Handler.drop.site = tapeCode Emitter.drop.entry := by decide +kernel
  intro s input
  exact ((Emitter.drop.run nonempty r scratch₁ scratch₂).trans
    (return_dispatch reserve (emitted 5 r))) s ⟨input.1.trans start, input.2⟩

end PalomarI0469.NativeDrop
