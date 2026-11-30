module
public import I0469.FormulaMacros

@[expose] public section
namespace PalomarI0469.SymbolicFormula
open NativeControl FormulaMacros M6.Source.Cantor

/-- Retain Cantor numerals as expressions during the kernel checks. -/
inductive Value where
  | input (rank : Fin 9)
  | number (n : Nat)
  | packed (head tail : Value)
  | tagged (tag : Nat) (left right : Value)
  deriving DecidableEq

def Value.eval (r : Registers) : Value → Nat
  | .input i => r i
  | .number n => n
  | .packed a b => pair (a.eval r) (b.eval r)
  | .tagged tag a b => NativeFormula.tagged tag (a.eval r) (b.eval r)

def Value.closed : Value → Bool
  | .input _ => false
  | .number _ => true
  | .packed a b | .tagged _ a b => a.closed && b.closed

theorem Value.eval_closed (word : Value) (h : word.closed = true) (r s : Registers) :
    word.eval r = word.eval s := by
  induction word with
  | input _ => simp [Value.closed] at h
  | number _ => rfl
  | packed a b ih₁ ih₂ | tagged _ a b ih₁ ih₂ =>
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    simp only [Value.eval, ih₁ ha, ih₂ hb]

/-- Inspect the constructor tree while leaving every Cantor numeral
unevaluated. The only literal formula constants are truth and the
self-membership atom. -/
def Value.formula? : Value → Option NativeFormula.Formula
  | .number 0 => some .truth
  | .number 1 => some (.mem 0 0)
  | .tagged 0 a b => do return .imp (← a.formula?) (← b.formula?)
  | .tagged 1 (.number a) (.number b) => some (.mem a b)
  | .tagged 2 (.number a) b => do return .all a (← b.formula?)
  | .tagged 3 (.number a) (.number b) => some (.equal a b)
  | _ => none

theorem Value.formula_code {tree : Value} {f : NativeFormula.Formula}
    (parsed : tree.formula? = some f) (r : Registers) : tree.eval r = NativeFormula.code f := by
  induction tree generalizing f with
  | input _ | packed _ _ _ _ => simp [Value.formula?] at parsed
  | number n =>
    rcases n with _ | _ | n <;> simp [Value.formula?] at parsed <;> subst f <;> rfl
  | tagged tag a b left right =>
    rcases tag with _ | _ | _ | _ | tag
    · simp only [Value.formula?] at parsed
      obtain ⟨p, aRead, more⟩ := Option.bind_eq_some_iff.mp parsed
      obtain ⟨q, bRead, same⟩ := Option.bind_eq_some_iff.mp more
      have eq : I0451.Logic.Formula.imp p q = f := Option.some.inj same
      subst f
      simp [Value.eval, NativeFormula.code, NativeFormula.imp, left aRead, right bRead]
    · cases a <;> cases b <;> simp [Value.formula?] at parsed <;> subst f <;> rfl
    · cases a with
      | input _ | packed _ _ | tagged _ _ _ => simp [Value.formula?] at parsed
      | number n =>
        change (b.formula?).bind (fun q => some (.all n q)) = some f at parsed
        obtain ⟨q, bRead, same⟩ := Option.bind_eq_some_iff.mp parsed
        have eq : I0451.Logic.Formula.all n q = f := Option.some.inj same
        subst f
        simp [Value.eval, NativeFormula.code, NativeFormula.all, right bRead]
    · cases a <;> cases b <;> simp [Value.formula?] at parsed <;> subst f <;> rfl
    · cases a <;> cases b <;> simp [Value.formula?] at parsed

abbrev Bank := Fin 9 → Value

def bankMatches (a b : Bank) : Bool := (List.finRange 9).all fun i => decide (a i = b i)

theorem banks_equal {a b : Bank} (check : bankMatches a b = true) : a = b :=
  funext fun i => of_decide_eq_true (List.all_eq_true.mp check i (List.mem_finRange i))

def put (s : Bank) (i : Fin 9) (v : Value) : Bank := fun j => if j = i then v else s j

def values (s : Bank) (r : Registers) : Registers := fun i => (s i).eval r

@[simp] theorem values_input (r : Registers) : values Value.input r = r := by
  funext i
  rfl

@[simp] theorem values_put (s : Bank) (i : Fin 9) (v : Value) (r : Registers) :
    values (put s i v) r = write (values s r) i (v.eval r) := by
  funext j
  by_cases h : j = i <;> simp [values, put, write, h]

def push (s : Bank) : Bank := put (put s 1 (.number 0)) 2 (.packed (s 1) (s 2))

@[simp] theorem values_push (s : Bank) (r : Registers) : values (push s) r = NativeStack.saved (values s r) := by
  simp only [push, values_put, Value.eval, NativeStack.saved] <;> rfl

def step (op : Macro) (s : Bank) : Option Bank :=
  match op with
  | .literal n => some (put (push s) 1 (.number n))
  | .param i => some (put (push s) 1 (s (paramRank i)))
  | .clear i => some (put s (paramRank i) (.number 0))
  | .bump i => match s (paramRank i) with
    | .number n => some (put s (paramRank i) (.number (n + 1)))
    | _ => none
  | .combine tag => match s 2 with
    | .packed head tail => some (put (put s 2 tail) 1 (.tagged tag head (s 1)))
    | _ => none

private theorem step_sound {op : Macro} {s t : Bank} (ok : step op s = some t) (r : Registers) :
    op.effect (values s r) = values t r := by
  cases op with
  | literal n =>
    have same : put (push s) 1 (.number n) = t := Option.some.inj ok
    subst t
    simp only [Macro.effect, values_put, values_push, Value.eval]
  | param i =>
    have same : put (push s) 1 (s (paramRank i)) = t := Option.some.inj ok
    subst t
    simp only [Macro.effect, values_put, values_push, NativeStack.emitted, values]
  | clear i =>
    have same : put s (paramRank i) (.number 0) = t := Option.some.inj ok
    subst t
    simp only [Macro.effect, values_put, Value.eval]
  | bump i =>
    cases h : s (paramRank i) <;> simp [step, h] at ok
    subst t
    simp only [Macro.effect, values_put, Value.eval]
    simp [values, h, Value.eval]
  | combine tag =>
    cases h : s 2 <;> simp [step, h] at ok
    rename_i head tail
    subst t
    have decoded : decode (values s r 2) = (head.eval r, tail.eval r) := by
      simp [values, h, Value.eval, decode_pair]
    simp only [Macro.effect, values_put, Value.eval, NativeCons.resultWithTag, NativeCons.result,
      decoded, write_at, write_twice, NativeFormula.imp, NativeFormula.tagged, Nat.add_zero] <;> rfl

def run : List Macro → Bank → Option Bank
  | [], s => some s
  | op :: rest, s => (step op s).bind (run rest)

theorem run_sound {ops : List Macro} {s t : Bank} (ok : run ops s = some t) (r : Registers) :
    FormulaMacros.run ops (values s r) = values t r := by
  induction ops generalizing s with
  | nil => exact congrArg (fun u => values u r) (Option.some.inj ok)
  | cons op rest ih =>
    simp only [run] at ok
    obtain ⟨middle, one, more⟩ := Option.bind_eq_some_iff.mp ok
    exact (congrArg (FormulaMacros.run rest) (step_sound one r)).trans (ih more)

end PalomarI0469.SymbolicFormula
