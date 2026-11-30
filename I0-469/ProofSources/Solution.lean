module
public import I0469.I0Nonhalting
public import I0469.Statement
public import I0469.I0Independence
public import I0469.TableFacts
public import I0469.StateMerge
public import I0469.CanonicalDecoder
public import I0469.ArithmeticStep
public import I0469.NativeStartup
public import I0469.NativeScheduler
public import I0469.DependentChoice

@[expose] public section
namespace PalomarI0469
open BinaryTape

set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

private theorem step_target {c d : Conf} (h : step machine c = some d) :
    d.q ≤ 469 := by
  obtain ⟨q, l, r⟩ := c
  have valid := table_target q (r.headD false)
  cases row : machine q (r.headD false) with
  | none => simp only [step, row, reduceCtorEq] at h
  | some rowData =>
    obtain ⟨w, dir, next⟩ := rowData
    simp only [row, Option.all_some] at valid
    cases dir <;> simp only [step, row, Option.some.injEq] at h <;> subst d <;>
      simpa [zc, zl] using valid

private theorem run_target (n : Nat) {c d : Conf} (hc : c.q ≤ 469)
    (h : run machine n c = some d) : d.q ≤ 469 := by
  induction n generalizing c with
  | zero =>
    have eq : c = d := Option.some.inj h
    exact eq ▸ hc
  | succ n ih =>
    cases move : step machine c with
    | none => simp [run, move] at h
    | some next => exact ih (step_target move) (by simpa [run, move] using h)

/-- The designated halt label is the only terminal state reachable from blank. -/
theorem halts_iff_reaches_halt :
    Halts machine blank ↔ ∃ c, Reach machine blank c ∧ c.q = 469 := by
  constructor
  · rintro ⟨c, ⟨n, runEq⟩, terminal⟩
    have bound := run_target n (c := blank) (by decide) runEq
    have ge : 469 ≤ c.q := by
      by_cases lt : c.q < 469
      · have existsRow := (table_total c.q (c.r.headD false)).mpr lt
        cases row : machine c.q (c.r.headD false) with
        | none => simp only [row, Option.isSome_none, Bool.false_eq_true] at existsRow
        | some rowData =>
          obtain ⟨w, dir, next⟩ := rowData
          cases dir <;> simp only [step, row, reduceCtorEq] at terminal
      · omega
    exact ⟨c, ⟨n, runEq⟩, by omega⟩
  · rintro ⟨c, reach, halt⟩
    have noRow : machine c.q (c.r.headD false) = none := by
      simp [machine, workingStates, halt]
    exact ⟨c, reach, by simp only [step, noRow]⟩

theorem loader_exact : (run machine 39753 blank).map pack = some loaderExit :=
  (pack_run machine 39753 blank).trans packed_loader_exact

theorem calibration_exact : (run machine 1005660 blank).map pack = some calibrationExit :=
  (pack_run machine 1005660 blank).trans packed_calibration_exact

theorem loaderReplay : LoaderClaim :=
  ⟨rfl, table_total, table_target, halt_edge, loader_exact, calibration_exact, rfl, rfl⟩

end PalomarI0469


namespace PalomarI0469.Standalone

/-- Consistency rules out halting and a proof of nonhalting. Arithmetic
Σ₁ soundness also rules out a proof of halting. -/
theorem exactClaim : ExactClaim :=
  HereditaryReader.assemble_of_arithmetic_preservation SetForcing.preserves_halting

end PalomarI0469.Standalone
