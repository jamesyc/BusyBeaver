module
public import Turing.Logic.Membership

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

structure ScopedFormula (depth : Nat) where
  formula : Formula
  bound : Bound formula depth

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

end ScopedFormula
end Turing.Logic.Membership
