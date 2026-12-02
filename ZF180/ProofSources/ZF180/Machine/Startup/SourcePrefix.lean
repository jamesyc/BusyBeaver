module
public import ZF180.Machine.Startup.Initial
public import ZF180.Machine.Control.Checks
public import ZF192Support.Machine.RegisterProgram.Simulation
public import Mathlib.Data.Fin.VecNotation

@[expose] public section
namespace M180.Calibration
open RegisterMachine.Source RegisterMachine.SourceSimulation

def scalarRun (next : ScalarState → Option ScalarState) : Nat → ScalarState → Option ScalarState
  | 0, s => some s
  | k + 1, s => (next s).bind (scalarRun next k)

theorem terminates_iff_of_run {next : ScalarState → Option ScalarState} {k : Nat}
    {s t : ScalarState} (h : scalarRun next k s = some t) :
    Terminates next s ↔ Terminates next t := by
  induction k generalizing s with
  | zero =>
    obtain rfl : s = t := Option.some.inj h
    rfl
  | succ k ih =>
    cases step : next s with
    | none => simp [scalarRun, step] at h
    | some u =>
      have tail : scalarRun next k u = some t := by simpa [scalarRun, step] using h
      rw [← ih tail]
      constructor
      · intro stop
        cases stop with
        | done endRun => simp [step] at endRun
        | more mid stop =>
          have eq := Option.some.inj (step.symm.trans mid)
          exact eq.symm ▸ stop
      · exact .more step

/-- The exact contextual source seed, after putting its values in physical slot order. -/
def sourceSeed : ScalarState := ⟨21, fun r => if r = 0 then 2 else 0⟩

private def stateView (s : ScalarState) : Nat × List Nat := (s.pc, List.ofFn s.registers)

private theorem stateView_injective : Function.Injective stateView := by
  rintro ⟨pc, regs⟩ ⟨pc', regs'⟩ h
  have hp : pc = pc' := congrArg Prod.fst h
  have hs : List.ofFn regs = List.ofFn regs' := congrArg Prod.snd h
  have hr : regs = regs' := by
    funext i
    have eq := congrArg (fun xs : List Nat => xs[i.val]?) hs
    simpa only [List.getElem?_ofFn, dif_pos i.isLt, Option.some.injEq] using eq
  subst pc'
  subst regs'
  rfl

private theorem checked_run {a : Option ScalarState} {s : ScalarState}
    (h : a.map stateView = some (stateView s)) : a = some s := by
  cases a with
  | none => simp at h
  | some t => exact congrArg some (stateView_injective (Option.some.inj h))

/-- Every one of the 76 source instructions exists, and the result is the blank-run frame's seed. -/
theorem source_prefix : scalarRun (scalarNext M180.Control.machineProgram) 76 sourceSeed =
    some sourceStart := by
  apply checked_run
  decide +kernel

/-- The clean native dispatcher has only the candidate register set. -/
def nativeSeed (candidate : Nat) : ScalarState := ⟨25, ![0, 0, 0, 0, 0, 0, candidate, 0, 0]⟩

/-- The native program reaches the clean candidate-three checkpoint in 87 instructions. -/
theorem native_prefix :
    scalarRun (scalarNext M180.Control.compilerProgram) 87 (nativeSeed 2) = some (nativeSeed 3) := by
  apply checked_run
  decide +kernel

end M180.Calibration
