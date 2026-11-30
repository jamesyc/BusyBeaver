module
public import ZF192Support.Execution.Registers.Commands.AX.GateCore
public import ZF192Support.Execution.Registers.Commands.AX.Operations
public import ZF192Support.Execution.Registers.Commands.Boundary
public import ZF192Support.Execution.Registers.Arithmetic.CopyLoop
public meta import Mathlib.Tactic.FinCases

@[expose] public section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

namespace ZF192Support.NativeAXGate
open ZF192Support.NativeSource ZF192Support.NativeCommands RegisterMachine.Source.CommandLayout
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

private theorem copyParameter (n l w t a d h : M) :
    nativeReaches (cfg (axGateEntry : M) n l w t a d h 0 0)
      (cfg (axCompareHead : M) n l w t 0 d h a a) := by
  let registers := frame n l w t a d h 0 0
  have rows : NativeCopyLoop.Bound axGateEntry 4 5 8 := by constructor <;> decide +kernel
  have state_eq (pc src dst scratch : M) :
      NativeCopyLoop.state 4 5 8 registers pc src dst scratch =
        cfg pc n l w t src d h scratch dst := by
    unfold NativeCopyLoop.state cfg
    congr 1
    funext j
    fin_cases j <;> rfl
  simpa only [NativeCopyLoop.drainTerminates, state_eq, zero_add,
    show axGateEntry + 4 = axCompareHead by decide +kernel] using
    NativeCopyLoop.drain_terminates rows registers a 0 0

private theorem loadComparisonScratch (n l w t a d h x y : M) :
    nativeReaches (cfg (axLoadScratch : M) n l w t a d h x y)
      (cfg (axLoadOffset : M) n l w t a d h (x + y) 0) := by
  let registers := frame n l w t a d h x y
  have rows : NativeTransfer.Bound axLoadScratch 5 8 := by constructor <;> decide +kernel
  have state_eq (pc src dst : M) :
      NativeTransfer.transferState 5 8 registers pc src dst = cfg pc n l w t a d h dst src := by
    unfold NativeTransfer.transferState cfg
    congr 1
    funext j
    fin_cases j <;> rfl
  simpa only [NativeTransfer.terminates, state_eq,
    show axLoadScratch + 3 = axLoadOffset by decide +kernel] using
    NativeTransfer.native_transfer rows registers y x

private theorem loadComparisonOffset (n l w t a d h x y : M) :
    nativeReaches (cfg (axLoadOffset : M) n l w t a d h x y)
      (cfg (axCompareOffset : M) n l w t a 0 (h + d) x y) := by
  let registers := frame n l w t a d h x y
  have rows : NativeTransfer.Bound axLoadOffset 3 7 := by constructor <;> decide +kernel
  have state_eq (pc src dst : M) :
      NativeTransfer.transferState 3 7 registers pc src dst = cfg pc n l w t a src dst x y := by
    unfold NativeTransfer.transferState cfg
    congr 1
    funext j
    fin_cases j <;> rfl
  simpa only [NativeTransfer.terminates, state_eq,
    show axLoadOffset + 3 = axCompareOffset by decide +kernel] using
    NativeTransfer.native_transfer rows registers d h

private theorem returnToDispatch (n l w t : M) :
    nativeReaches (cfg (axReturn : M) n l w t 0 0 0 0 0) (cfg 25 n l w t 0 0 0 0 0) := by
  have join : programStep (cfg (axReturn : M) n l w t 0 0 0 0 0)
      (cfg (mpReturn : M) n l w t 0 0 0 0 0) :=
    ⟨axReturn, by decide, rfl, .jump mpReturn, by decide, rfl⟩
  exact nativeReaches_trans (nativeReaches_step join) (resumeDispatcher n l ⟨t, w, 0, 0⟩)

/-- Return the prepared gate only when the parameter differs from both labels. -/
theorem finishAxiom (n : M) (s : NativeAX.Store M) :
    nativeReaches (NativeAX.config axGateEntry n s)
      (NativeAX.config 25 n
        ⟨if s.a ≠ s.d ∧ s.a ≠ s.h then s.t else 0, 0, 0, 0, s.l, s.w⟩) := by
  rcases s with ⟨t, a, d, h, l, w⟩
  have copy := copyParameter n l w t a d h
  have head := checkHead n l w t 0 d h a a
  have scratch := loadComparisonScratch n l w (if h = a then 0 else t) 0 d 0 0 a
  have offset := loadComparisonOffset n l w (if h = a then 0 else t) 0 d 0 a 0
  simp only [zero_add] at scratch offset
  have check := checkOffset n l w (if h = a then 0 else t) 0 0 d a 0
  have resume := returnToDispatch n l w (if d = a then 0 else if h = a then 0 else t)
  have result := nativeReaches_trans copy (nativeReaches_trans head
    (nativeReaches_trans scratch (nativeReaches_trans offset (nativeReaches_trans check resume))))
  by_cases hd : a = d <;> by_cases hh : a = h <;>
    simpa [NativeAX.config, cfg, hd, hh, eq_comm] using result

end ZF192Support.NativeAXGate
