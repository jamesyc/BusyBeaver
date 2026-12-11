module
public import Turing.Logic.Membership.Renaming
public import Turing.Logic.Membership.Soundness

/-! Formulas constructed with binder levels. A variable belongs to a specific
scope. Under another binder, use `outer.weaken` to refer to it. -/
@[expose] public section
namespace Turing.Logic.Membership

/-- A binder level. Level zero names the outermost binder. -/
structure Level (depth : Nat) where
  val : Nat
  isLt : val < depth
  deriving DecidableEq

namespace Level

def ofNat? (depth n : Nat) : Option (Level depth) :=
  if h : n < depth then some ⟨n, h⟩ else none

def weaken (x : Level d) : Level (d + 1) := ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩

def newest (d : Nat) : Level (d + 1) := ⟨d, Nat.lt_succ_self d⟩

def index (x : Level d) : Fin d := ⟨d - (x.val + 1), by have := x.isLt; omega⟩

end Level

namespace ScopedFormula

def falsity : ScopedFormula d := ⟨.bot, trivial⟩
def eq (x y : Level d) : ScopedFormula d := ⟨.eq x.index y.index, x.index.isLt, y.index.isLt⟩
def mem (x y : Level d) : ScopedFormula d := ⟨.mem x.index y.index, x.index.isLt, y.index.isLt⟩
def both (p q : ScopedFormula d) : ScopedFormula d := ⟨.and p.formula q.formula, p.bound, q.bound⟩
def either (p q : ScopedFormula d) : ScopedFormula d := ⟨.or p.formula q.formula, p.bound, q.bound⟩
def implies (p q : ScopedFormula d) : ScopedFormula d := ⟨.imp p.formula q.formula, p.bound, q.bound⟩
def every (body : Level (d+1) → ScopedFormula (d+1)) : ScopedFormula d :=
  let p := body (Level.newest d)
  ⟨.all p.formula, p.bound⟩
def someSet (body : Level (d+1) → ScopedFormula (d+1)) : ScopedFormula d :=
  let p := body (Level.newest d)
  ⟨.ex p.formula, p.bound⟩

/-- Universal quantification over the elements of an existing set. -/
def eachIn (domain : Level d) (body : Level (d + 1) → ScopedFormula (d + 1)) : ScopedFormula d :=
  every fun x => implies (mem x domain.weaken) (body x)

/-- Rename free de Bruijn slots, preserving the scope invariant. -/
def rename (p : ScopedFormula n) (f : Fin n → Fin m) : ScopedFormula m :=
  let raw : Nat → Nat := fun i => if h : i < n then (f ⟨i, h⟩).val else 0
  ⟨Membership.rename raw p.formula,
    rename_bounded p.formula p.bound raw (fun i hi => by simp only [raw, dite_eq_left hi]; exact (f ⟨i, hi⟩).isLt)⟩

/-- Carry an existing formula under one fresh innermost binder. -/
def weaken (p : ScopedFormula n) : ScopedFormula (n + 1) :=
  ⟨shift p.formula, rename_bounded p.formula p.bound Nat.succ (fun _ hi => Nat.succ_lt_succ hi)⟩

/-- Instantiate the innermost variable and remove its binder slot. -/
def instantiate (p : ScopedFormula (n + 1)) (value : Fin n) : ScopedFormula n :=
  ⟨subst value.val p.formula, rename_bounded p.formula p.bound (substMap value.val) (by
    intro i hi
    cases i with
    | zero => exact value.isLt
    | succ i => exact Nat.lt_of_succ_lt_succ hi)⟩

def neg (p : ScopedFormula d) : ScopedFormula d := implies p falsity

def someIn (domain : Level d) (body : Level (d + 1) → ScopedFormula (d + 1)) : ScopedFormula d :=
  someSet fun x => both (mem x domain.weaken) (body x)

end ScopedFormula

/-- Evaluate only the free slots a formula actually admits. In particular,
closed formulas can be evaluated even on an empty carrier. -/
def Formula.evalScoped {V : Type u} (E : V → V → Prop) :
    (p : Formula) → {n : Nat} → Bound p n → (Fin n → V) → Prop
  | .bot, _, _, _ => False
  | .mem i j, _, h, env => E (env ⟨i, h.1⟩) (env ⟨j, h.2⟩)
  | .eq i j, _, h, env => env ⟨i, h.1⟩ = env ⟨j, h.2⟩
  | .and p q, _, h, env => p.evalScoped E h.1 env ∧ q.evalScoped E h.2 env
  | .or p q, _, h, env => p.evalScoped E h.1 env ∨ q.evalScoped E h.2 env
  | .imp p q, _, h, env => p.evalScoped E h.1 env → q.evalScoped E h.2 env
  | .all p, _, h, env => ∀ x, p.evalScoped E h (Fin.cases x env)
  | .ex p, _, h, env => ∃ x, p.evalScoped E h (Fin.cases x env)

theorem Formula.evalScoped_iff_eval {V : Type u} (E : V → V → Prop)
    (p : Formula) {n : Nat} (bound : Bound p n) (env : Fin n → V) (total : Nat → V)
    (agrees : ∀ i : Fin n, env i = total i.val) :
    p.evalScoped E bound env ↔ Membership.eval E p total := by
  induction p generalizing n total with
  | bot => rfl
  | mem i j => simp only [evalScoped, Membership.eval, agrees]
  | eq i j => simp only [evalScoped, Membership.eval, agrees]
  | and p q hp hq => exact and_congr (hp bound.1 env total agrees) (hq bound.2 env total agrees)
  | or p q hp hq => exact or_congr (hp bound.1 env total agrees) (hq bound.2 env total agrees)
  | imp p q hp hq => exact imp_congr (hp bound.1 env total agrees) (hq bound.2 env total agrees)
  | all p ih =>
    apply forall_congr'
    intro x
    apply ih bound (Fin.cases x env) (pushValue total x)
    intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact agrees i
  | ex p ih =>
    apply exists_congr
    intro x
    apply ih bound (Fin.cases x env) (pushValue total x)
    intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact agrees i

namespace ScopedFormula

def eval {V : Type u} (E : V → V → Prop) (p : ScopedFormula n) (env : Fin n → V) : Prop :=
  p.formula.evalScoped E p.bound env

theorem eval_iff_eval {V : Type u} (E : V → V → Prop) (p : ScopedFormula n)
    (env : Fin n → V) (total : Nat → V) (agrees : ∀ i : Fin n, env i = total i.val) :
    p.eval E env ↔ Membership.eval E p.formula total :=
  p.formula.evalScoped_iff_eval E p.bound env total agrees

/-- Finite assignments can be extended when a default point is available. -/
def extendEnv {V : Type u} (env : Fin n → V) (default : V) : Nat → V :=
  fun i => if h : i < n then env ⟨i, h⟩ else default

@[simp] theorem extendEnv_at {V : Type u} (env : Fin n → V) (default : V) (i : Fin n) :
    extendEnv env default i.val = env i := by
  simp [extendEnv, i.isLt]

theorem eval_extend {V : Type u} (E : V → V → Prop) (p : ScopedFormula n)
    (env : Fin n → V) (default : V) :
    p.eval E env ↔ Membership.eval E p.formula (extendEnv env default) :=
  p.eval_iff_eval E env _ (fun i => (extendEnv_at env default i).symm)

end ScopedFormula
end Turing.Logic.Membership
