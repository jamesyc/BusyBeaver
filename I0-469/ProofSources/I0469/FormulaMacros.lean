module
public import I0469.NativeCons

@[expose] public section
namespace PalomarI0469.FormulaMacros
open NativeControl NativeStack NativeResolver

inductive Macro where
  | literal (n : Nat)
  | param (i : Fin 3)
  | combine (tag : Nat)
  | bump (i : Fin 3)
  | clear (i : Fin 3)

def paramRank (i : Fin 3) : Fin 9 := ⟨i.val + 3, by omega⟩

def Macro.effect : Macro → Registers → Registers
  | .literal n, r => write (saved r) 1 n
  | .param i, r => emitted (paramRank i) r
  | .combine tag, r => NativeCons.resultWithTag tag r
  | .bump i, r => write r (paramRank i) (r (paramRank i) + 1)
  | .clear i, r => write r (paramRank i) 0

def Macro.resolve : Macro → Site → Option Site
  | .literal n, s => (pushEnd s).bind fun t => increments n t 1
  | .param i, s => emitEnd s (paramRank i)
  | .combine tag, s => NativeCons.resolve s tag
  | .bump i, s => increment s (paramRank i)
  | .clear i, s => drainEnd s (paramRank i)

private theorem param_distinct (i : Fin 3) (j : Fin 9) (outside : j.val < 3 ∨ 6 ≤ j.val) :
    paramRank i ≠ j := by
  intro same
  have rank := congrArg Fin.val same
  have bound := i.isLt
  simp only [paramRank] at rank
  omega

theorem Macro.resolve_sound {op : Macro} {a b : Site} (ok : op.resolve a = some b)
    {reserve : List Nat} (nonempty : reserve ≠ []) (r : Registers) (first : r 6 = 0) (second : r 7 = 0) :
    Advances reserve a r b (op.effect r) := by
  cases op with
  | literal n =>
    simp only [Macro.resolve] at ok
    obtain ⟨mid, push, inc⟩ := Option.bind_eq_some_iff.mp ok
    have path := ((push_sound push).run nonempty r first second).trans
      ((increments_sound inc).run nonempty (saved r))
    simpa [Macro.effect, saved] using path
  | param i =>
    exact (emit_sound ok).run (param_distinct i 1 (by decide)) (param_distinct i 2 (by decide))
      (param_distinct i 6 (by decide)) nonempty r first second
  | combine tag => exact NativeCons.resolve_sound ok nonempty r first second
  | bump i => exact (increment_sound ok).run nonempty r
  | clear i => exact (drain_sound ok).run nonempty r

private theorem Macro.keeps_scratch (op : Macro) (r : Registers) :
    op.effect r 6 = r 6 ∧ op.effect r 7 = r 7 := by
  cases op with
  | bump i | clear i =>
    have a := (param_distinct i 6 (by decide)).symm
    have b := (param_distinct i 7 (by decide)).symm
    simp [Macro.effect, a, b]
  | literal _ | param _ | combine _ =>
    simp [Macro.effect, saved, emitted, NativeCons.resultWithTag, NativeCons.result]

def run : List Macro → Registers → Registers
  | [], r => r
  | op :: rest, r => run rest (op.effect r)

theorem run_append (a b : List Macro) (r : Registers) : run (a ++ b) r = run b (run a r) := by
  induction a generalizing r with
  | nil => rfl
  | cons op rest ih => exact ih (op.effect r)

theorem run_keeps_scratch (ops : List Macro) (r : Registers) :
    run ops r 6 = r 6 ∧ run ops r 7 = r 7 := by
  induction ops generalizing r with
  | nil => exact ⟨rfl, rfl⟩
  | cons op rest ih =>
    obtain ⟨a, b⟩ := ih (op.effect r)
    obtain ⟨c, d⟩ := op.keeps_scratch r
    exact ⟨a.trans c, b.trans d⟩

def resolve : List Macro → Site → Option Site
  | [], site => some site
  | op :: rest, site => (op.resolve site).bind (resolve rest)

theorem run_resolves {ops : List Macro} {a b : Site} (ok : resolve ops a = some b)
    {reserve : List Nat} (nonempty : reserve ≠ []) (r : Registers) (first : r 6 = 0) (second : r 7 = 0) :
    Advances reserve a r b (run ops r) := by
  induction ops generalizing a r with
  | nil =>
    have same : a = b := Option.some.inj ok
    subst b
    exact Advances.refl reserve a r
  | cons op rest ih =>
    simp only [resolve] at ok
    obtain ⟨mid, path, tail⟩ := Option.bind_eq_some_iff.mp ok
    have clear := op.keeps_scratch r
    exact (Macro.resolve_sound path nonempty r first second).trans
      (ih tail (op.effect r) (clear.1.trans first) (clear.2.trans second))

end PalomarI0469.FormulaMacros
