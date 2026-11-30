module
public import I0469.ArithmeticHalting
public import I0469.Bootstrap
public import I0469.Window
public import I0451.ArithmeticTape

@[expose] public section
namespace PalomarI0469.ArithmeticMachine
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open I0451.Arithmetization
open ArithmeticHalting (table row_exact)

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable def window (w : Window) (l r : V) : V :=
  modelConfig w.state (w.left.foldr modelPush l) (w.right.foldr modelPush r)

theorem row_transition {q next : Nat} {read write right : Bool}
    (row : machine q read = some (write, right, next)) :
    I0451.row table q read = I0451.transition write right next := by
  rw [row_exact, row] <;> rfl

/-- One finite-window step works over arbitrary arithmetic-model tape tails. -/
theorem window_step {a b : Window} (edge : Window.step machine a = some b) (l r : V) :
    modelTick table (window a l r) = window b l r := by
  obtain ⟨q, left, right⟩ := a
  cases right with
  | nil => simp [Window.step] at edge
  | cons read bits =>
    cases row : machine q read with
    | none => simp [Window.step, row] at edge
    | some act =>
      obtain ⟨write, direction, next⟩ := act
      cases direction with
      | false =>
        cases left with
        | nil => simp [Window.step, row] at edge
        | cons cell rest =>
          have shape : b = ⟨next, rest, cell :: write :: bits⟩ := by
            simpa [Window.step, row] using edge.symm
          subst b
          exact model_step_left (row_transition row) cell (rest.foldr modelPush l) (bits.foldr modelPush r)
      | true =>
        have shape : b = ⟨next, write :: left, bits⟩ := by
          simpa [Window.step, row] using edge.symm
        subst b
        exact model_step_right (row_transition row) (left.foldr modelPush l) (bits.foldr modelPush r)

/-- Checked decoder windows lift to the model's arithmetic trace. -/
theorem window_run {a b : Window} {n : Nat} (ran : Window.run machine n a = some b) (l r : V) :
    trace table (n : V) (window a l r) = window b l r := by
  induction n generalizing a with
  | zero =>
    have same : a = b := Option.some.inj ran
    subst b
    simp
  | succ n ih =>
    cases edge : Window.step machine a with
    | none => simp [Window.run, edge] at ran
    | some next =>
      rw [show ((n + 1 : Nat) : V) = 1 + (n : V) by simp [add_comm], trace_add]
      have first : trace table (1 : V) (window a l r) = window next l r := by
        simpa only [zero_add, trace_zero] using
          (trace_succ table (0 : V) (window a l r)).trans (by rw [trace_zero]; exact window_step edge l r)
      rw [first]
      exact ih (by simpa [Window.run, edge] using ran)

theorem row_halt (r : V) : modelDigit table (workingStates : V) r = 0 := by
  obtain ⟨read, _, digit⟩ := modelDigit_has_literal_read table workingStates r
  have empty : I0451.row table workingStates read = 0 := by
    rw [row_exact]
    simp [machine]
  simpa [empty] using digit

private theorem totalRun_of_run {n : Nat} {first last : I0451.Config}
    (reaches : I0451.run table n first = some last) : I0451.Arithmetization.totalRun table n first = last := by
  induction n generalizing first with
  | zero => exact Option.some.inj reaches
  | succ n ih =>
    cases edge : I0451.step table first with
    | none => simp [I0451.run, edge] at reaches
    | some next =>
      simpa [totalRun, totalStep, edge] using ih (show I0451.run table n next = some last by
        simpa [I0451.run, edge] using reaches)

private theorem atTime_eval (state n : V) :
    (machineBlueprint table).resultDef.val.Evalb ![state, n] ↔ state = atTime table n := by
  have empty : (fun _ : Fin 0 => n) = (![] : Fin 0 → V) := Subsingleton.elim _ _
  simp [(machineConstruction (V := V) table).result_defined_iff, atTime, empty]

/-- Every verified standard blank-run checkpoint holds at the same
numerals in an arbitrary model of the arithmetic used for proof transport. -/
theorem model_checkpoint {n : Nat} {p : Packed} (reaches : packedRun machine n start = some p) :
    atTime table (n : V) = modelConfig p.1 (p.2.1 : V) (p.2.2 : V) := by
  have tape : I0451.run table n (I0451.blank 0) = some (ArithmeticHalting.config p) := by
    change I0451.run table n (ArithmeticHalting.config (pack blank)) = _
    rw [ArithmeticHalting.run_exact, ← Option.map_map, pack_run]
    change (packedRun machine n start).map ArithmeticHalting.config = _
    rw [reaches] <;> rfl
  let code : Nat := encodeConfig (ArithmeticHalting.config p)
  have standard : (machineBlueprint table).resultDef.val.Evalb (![code, n] : Fin 2 → Nat) := by
    apply (atTime_eval code n).mpr
    rw [atTime_nat, totalRun_of_run tape]
  have lifted := bold_sigma_one_completeness' (M := V) (machineBlueprint table).resultDef.sigma_prop standard
  have reads : (machineBlueprint table).resultDef.val.Evalb (![↑code, ↑n] : Fin 2 → V) := by
    simpa [numeral_eq_natCast, Function.comp_def, Matrix.comp_vecCons', Matrix.vec_single_eq_const] using lifted
  have value : (code : V) = atTime table (n : V) := (atTime_eval _ _).mp reads
  simpa [code, encodeConfig, ArithmeticHalting.config, modelConfig, nat_cast_pair] using value.symm

theorem model_loader : atTime table (39753 : V) = modelConfig loaderExit.1 (loaderExit.2.1 : V) (loaderExit.2.2 : V) :=
  model_checkpoint packed_loader_exact

theorem model_calibration :
    atTime table (1005660 : V) = modelConfig calibrationExit.1 (calibrationExit.2.1 : V) (calibrationExit.2.2 : V) :=
  model_checkpoint packed_calibration_exact

theorem halts_at {t left right : V} (terminal : atTime table t = modelConfig workingStates left right) :
    arithmeticHalting.val.Evalb (![] : Fin 0 → V) := by
  apply (haltsDef_eval table).mpr
  refine ⟨t, ?_⟩
  rw [terminal]
  simpa [modelConfig] using row_halt right

end PalomarI0469.ArithmeticMachine
