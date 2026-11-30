module
public import I0469.ArithmeticCons
public import I0469.FormulaWords

@[expose] public section
namespace PalomarI0469.ArithmeticMachine

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open I0451.Runtime (putRegister)
open NativeControl (Site)
open FormulaMacros (Macro paramRank)

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable def formulaMacro : Macro → (Fin 9 → V) → Fin 9 → V
  | .literal n, r => putRegister (savedRegisters r) 1 (n : V)
  | .param i, r => emittedRegisters (paramRank i) r
  | .combine tag, r => putRegister (consRegisters r) 1 (consRegisters r 1 + (tag : V))
  | .bump i, r => putRegister r (paramRank i) (r (paramRank i) + 1)
  | .clear i, r => putRegister r (paramRank i) 0

noncomputable def formulaRun : List Macro → (Fin 9 → V) → Fin 9 → V
  | [], r => r
  | op :: rest, r => formulaRun rest (formulaMacro op r)

theorem formulaRun_append (a b : List Macro) (r : Fin 9 → V) :
    formulaRun (a ++ b) r = formulaRun b (formulaRun a r) := by
  induction a generalizing r with
  | nil => rfl
  | cons op rest ih => exact ih (formulaMacro op r)

private theorem param_distinct (i : Fin 3) (j : Fin 9) (outside : j.val < 3 ∨ 6 ≤ j.val) : paramRank i ≠ j := by
  intro same
  have eq := congrArg Fin.val same
  have small := i.isLt
  simp only [paramRank] at eq
  omega

private theorem macro_preserves_scratch (op : Macro) (r : Fin 9 → V) :
    formulaMacro op r 6 = r 6 ∧ formulaMacro op r 7 = r 7 := by
  cases op with
  | bump i | clear i =>
    simp [formulaMacro, putRegister, (param_distinct i 6 (by decide)).symm, (param_distinct i 7 (by decide)).symm]
  | literal _ | param _ | combine _ => simp [formulaMacro, savedRegisters, emittedRegisters, consRegisters, putRegister]

theorem formulaRun_preserves_scratch (ops : List Macro) (r : Fin 9 → V) :
    formulaRun ops r 6 = r 6 ∧ formulaRun ops r 7 = r 7 := by
  induction ops generalizing r with
  | nil => exact ⟨rfl, rfl⟩
  | cons op rest ih =>
    obtain ⟨left, right⟩ := ih (formulaMacro op r)
    obtain ⟨first, second⟩ := macro_preserves_scratch op r
    exact ⟨left.trans first, right.trans second⟩

private theorem push_entry_fits {a b : Site} (route : NativeStack.Push a b) : a.length ≤ 131 := by
  obtain ⟨_, _, first, _, _⟩ := route.rows
  exact transfer_entry_fits first

private theorem macro_run {op : Macro} {a b : Site} (resolved : op.resolve a = some b) (fits : b.length ≤ 131) :
    a.length ≤ 131 ∧ ∀ (start : V) (reserve : List V) (r : Fin 9 → V),
      AtRegisters start reserve a r → reserve ≠ [] → r 6 = 0 → r 7 = 0 →
      AtRegisters start reserve b (formulaMacro op r) := by
  cases op with
  | literal n =>
    simp only [Macro.resolve] at resolved
    obtain ⟨mid, packed, inc⟩ := Option.bind_eq_some_iff.mp resolved
    have push := NativeResolver.push_sound packed
    have step := NativeResolver.increments_sound inc
    refine ⟨push_entry_fits push, fun start reserve r h nonempty first second => ?_⟩
    have saved := h.push push nonempty first second (inc_run_entry_fits step fits)
    simpa [formulaMacro, savedRegisters, putRegister] using saved.increment_run step nonempty fits
  | param i =>
    have emit := NativeResolver.emit_sound resolved
    obtain ⟨copy, restore, push, _, _⟩ := emit.rows
    exact ⟨push_entry_fits push, fun _ _ _ h nonempty first second =>
      h.emit emit (param_distinct i 1 (by decide)) (param_distinct i 2 (by decide))
        (param_distinct i 6 (by decide)) nonempty first second fits⟩
  | combine tag =>
    obtain ⟨stem, exit, site, path, inc⟩ := cons_path resolved
    refine ⟨site.symm ▸ decoded_site_fits path.unpack.take.1, fun _ _ _ h nonempty first second => ?_⟩
    rw [site] at h
    exact (h.cons path nonempty first second (inc_run_entry_fits inc fits)).increment_run inc nonempty fits
  | bump i =>
    have inc := NativeResolver.increment_sound resolved
    exact ⟨decoded_site_fits inc.1, fun _ _ _ h nonempty _ _ => h.increment inc nonempty fits⟩
  | clear i =>
    have drain := NativeResolver.drain_sound resolved
    exact ⟨drain_entry_fits drain, fun _ _ _ h nonempty _ _ => h.drain drain nonempty fits⟩

theorem formula_path {ops : List Macro} {a b : Site} (resolved : FormulaMacros.resolve ops a = some b) (fits : b.length ≤ 131) :
    a.length ≤ 131 ∧ ∀ (start : V) (reserve : List V) (r : Fin 9 → V),
      AtRegisters start reserve a r → reserve ≠ [] → r 6 = 0 → r 7 = 0 →
      AtRegisters start reserve b (formulaRun ops r) := by
  induction ops generalizing a with
  | nil =>
    have same : a = b := Option.some.inj resolved
    subst a
    exact ⟨fits, fun _ _ _ h _ _ _ => h⟩
  | cons op rest ih =>
    simp only [FormulaMacros.resolve] at resolved
    obtain ⟨mid, step, tail⟩ := Option.bind_eq_some_iff.mp resolved
    obtain ⟨midFits, remaining⟩ := ih tail
    obtain ⟨width, first⟩ := macro_run (V := V) step midFits
    refine ⟨width, fun start reserve r h nonempty left right => ?_⟩
    have scratches := macro_preserves_scratch op r
    exact remaining start reserve _ (first start reserve r h nonempty left right) nonempty
      (scratches.1.trans left) (scratches.2.trans right)

/-- Replay a checked formula word with the same macro boundaries and
ordinary model-valued registers. -/
theorem formula_replay {a : Site} {word : List FormulaWords.Block} (checked : FormulaWords.Checks a word)
    (fits : (FormulaWords.finish a word).length ≤ 131) :
    a.length ≤ 131 ∧ ∀ (start : V) (reserve : List V) (r : Fin 9 → V),
      AtRegisters start reserve a r → reserve ≠ [] → r 6 = 0 → r 7 = 0 →
      AtRegisters start reserve (FormulaWords.finish a word) (formulaRun (FormulaWords.operations word) r) := by
  induction word generalizing a with
  | nil => exact ⟨fits, fun _ _ _ h _ _ _ => h⟩
  | cons block rest ih =>
    obtain ⟨check, later⟩ := checked
    unfold FormulaWords.Block.check at check
    obtain ⟨ops, parsed, decoded⟩ := Option.bind_eq_some_iff.mp check
    have operations : block.ops = ops := by simp [FormulaWords.Block.ops, parsed]
    obtain ⟨middle, remaining⟩ := ih later fits
    obtain ⟨width, first⟩ := formula_path (V := V) decoded middle
    refine ⟨width, fun start reserve r h nonempty left right => ?_⟩
    have clean := formulaRun_preserves_scratch ops r
    have moved := remaining start reserve _ (first start reserve r h nonempty left right) nonempty
      (clean.1.trans left) (clean.2.trans right)
    simpa [FormulaWords.operations, FormulaWords.finish, operations, formulaRun_append] using moved

end PalomarI0469.ArithmeticMachine
