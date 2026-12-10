module
public import Std

/-! The named syntax and model predicates in the public statement. -/
@[expose] public section
namespace I0451.Logic
inductive NamedFormula where
  | truth
  | falsity
  | mem (x y : Nat)
  | equal (x y : Nat)
  | imp (left right : NamedFormula)
  | all (label : Nat) (body : NamedFormula)
  deriving DecidableEq

namespace NamedFormula
noncomputable def freeLabels (f : NamedFormula) : List Nat :=
  NamedFormula.rec (motive := fun _ => List Nat) [] []
    (fun a b => [a,b]) (fun a b => [a,b])
    (fun _ _ a b => a ++ b) (fun x _ a => a.filter (· != x)) f

end NamedFormula
end I0451.Logic

namespace I0451.Standalone

def pushValue {V : Type} (s : Nat → V) (x : V) (i : Nat) : V :=
  Nat.casesOn i x s

section InternalSets
variable {V : Type} (E : V → V → Prop)
def Empty (a : V) : Prop := ∀ x, ¬ E x a
def Succ (a b : V) : Prop := ∀ x, E x b ↔ E x a ∨ x = a
def Pair (a b p : V) : Prop := ∀ x, E x p ↔ x = a ∨ x = b
def OrderedPair (a b p : V) : Prop :=
 ∃ aa ab, Pair E a a aa ∧ Pair E a b ab ∧ Pair E aa ab p
def At (f x y : V) : Prop := ∃ p, E p f ∧ OrderedPair E x y p
/-- The function and its domain are elements of the model, not external maps. -/
def FunctionOn (f domain : V) : Prop :=
 (∀ x, E x domain → ∃ y, At E f x y ∧ ∀ z, At E f x z → z = y) ∧
 (∀ p, E p f → ∃ x y, E x domain ∧ OrderedPair E x y p)
def Inductive (a : V) : Prop :=
 (∃ z, Empty E z ∧ E z a) ∧ ∀ x, E x a → ∃ y, Succ E x y ∧ E y a
def Omega (w : V) : Prop :=
 Inductive E w ∧ ∀ a, Inductive E a → ∀ x, E x w → E x a
/-- Meaningful on actual ZF models, where a unique omega exists. -/
def NatObject (x : V) : Prop := ∃ w, Omega E w ∧ E x w
def Numeral (n : Nat) : V → Prop :=
  Nat.rec (motive := fun _ => V → Prop) (Empty E)
    (fun _ previous x => ∃ y, previous y ∧ Succ E y x) n

/-- Internal finite recursion, including nonstandard finite lengths. -/
def Add (a b c : V) : Prop :=
 NatObject E a ∧ NatObject E b ∧ NatObject E c ∧
 ∃ z domain f, Empty E z ∧ Succ E b domain ∧ FunctionOn E f domain ∧
 At E f z a ∧ At E f b c ∧
 (∀ i x, E i domain → At E f i x → NatObject E x) ∧
 ∀ i, E i b → ∃ j x y, Succ E i j ∧ At E f i x ∧ At E f j y ∧ Succ E x y
def Mul (a b c : V) : Prop :=
 NatObject E a ∧ NatObject E b ∧ NatObject E c ∧
 ∃ z domain f, Empty E z ∧ Succ E b domain ∧ FunctionOn E f domain ∧
 At E f z z ∧ At E f b c ∧
 (∀ i x, E i domain → At E f i x → NatObject E x) ∧
 ∀ i, E i b → ∃ j x y, Succ E i j ∧ At E f i x ∧ At E f j y ∧ Add E x a y
end InternalSets
inductive ArithTerm where
 | zero | one
 | var (index:Nat)
 | add (left right:ArithTerm)
 | mul (left right:ArithTerm)
inductive SigmaFormula where
 | atom (left right:ArithTerm) (equality positive:Bool)
 | conj (left right:SigmaFormula)
 | disj (left right:SigmaFormula)
 | exists_ (body:SigmaFormula)
 | forallLt (bound:ArithTerm) (body:SigmaFormula)
def ArithTerm.bound (t : ArithTerm) : Nat → Prop :=
  ArithTerm.rec (motive := fun _ => Nat → Prop) (fun _ => True) (fun _ => True)
    (fun i n => i < n) (fun _ _ a b n => a n ∧ b n) (fun _ _ a b n => a n ∧ b n) t

def SigmaFormula.bound (p : SigmaFormula) : Nat → Prop :=
  SigmaFormula.rec (motive := fun _ => Nat → Prop)
    (fun a b _ _ n => a.bound n ∧ b.bound n)
    (fun _ _ a b n => a n ∧ b n) (fun _ _ a b n => a n ∧ b n)
    (fun _ a n => a (n + 1)) (fun t _ a n => t.bound n ∧ a (n + 1)) p

noncomputable def ArithTerm.natValue (t : ArithTerm) : (Nat → Nat) → Nat :=
  ArithTerm.rec (motive := fun _ => (Nat → Nat) → Nat)
    (fun _ => 0) (fun _ => 1) (fun i s => s i)
    (fun _ _ a b s => a s + b s) (fun _ _ a b s => a s * b s) t

def SigmaFormula.natEval (p : SigmaFormula) : (Nat → Nat) → Prop :=
  SigmaFormula.rec (motive := fun _ => (Nat → Nat) → Prop)
    (fun a b eq pos s =>
      let P := if eq then a.natValue s = b.natValue s else a.natValue s < b.natValue s
      if pos then P else ¬ P)
    (fun _ _ a b s => a s ∧ b s) (fun _ _ a b s => a s ∨ b s)
    (fun _ a s => ∃ x : Nat, a (pushValue s x))
    (fun t _ a s => ∀ x : Nat, x < t.natValue s → a (pushValue s x)) p

/-- Relational arithmetic over an arbitrary membership model. -/
def ArithTerm.graph {V : Type} (E : V → V → Prop) (t : ArithTerm) : (Nat → V) → V → Prop :=
  ArithTerm.rec (motive := fun _ => (Nat → V) → V → Prop)
    (fun _ z => Numeral E 0 z) (fun _ z => Numeral E 1 z)
    (fun i s z => NatObject E z ∧ z = s i)
    (fun _ _ a b s z => ∃ x y, a s x ∧ b s y ∧ Add E x y z)
    (fun _ _ a b s z => ∃ x y, a s x ∧ b s y ∧ Mul E x y z) t

def SigmaFormula.internalEval {V : Type} (E : V → V → Prop) (p : SigmaFormula) : (Nat → V) → Prop :=
  SigmaFormula.rec (motive := fun _ => (Nat → V) → Prop)
    (fun a b eq pos s => ∃ x y, a.graph E s x ∧ b.graph E s y ∧
      (if pos then (if eq then x = y else E x y) else ¬ (if eq then x = y else E x y)))
    (fun _ _ a b s => a s ∧ b s) (fun _ _ a b s => a s ∨ b s)
    (fun _ a s => ∃ x : V, NatObject E x ∧ a (pushValue s x))
    (fun t _ a s => ∃ bound, t.graph E s bound ∧
      ∀ x : V, NatObject E x → E x bound → a (pushValue s x)) p

end I0451.Standalone

namespace I0451.Standalone

open I0451.Logic (NamedFormula)

/-- Update the value assigned to a single variable label. -/
def assign {V : Type} (s : Nat → V) (label : Nat) (x : V) : Nat → V :=
  fun i => if i = label then x else s i

/-- Truth of a membership formula with labeled variables. -/
def eval {V : Type} (E : V → V → Prop) (s : Nat → V) (p : NamedFormula) : Prop :=
  NamedFormula.rec (motive := fun _ => (Nat → V) → Prop)
    (fun _ => True) (fun _ => False)
    (fun a b env => E (env a) (env b)) (fun a b env => env a = env b)
    (fun _ _ a b env => a env → b env)
    (fun x _ a env => ∀ v, a (assign env x v)) p s

/-- ZF interpreted over a carrier and a binary membership relation. -/
structure Model {V : Type} (E : V → V → Prop) : Prop where
  empty : ∃ z : V, ∀ a : V, ¬ E a z
  extensionality : ∀ a b : V, (∀ x : V, E x a ↔ E x b) → a = b
  pairing : ∀ a b : V, ∃ z : V, ∀ x : V, E x z ↔ x = a ∨ x = b
  union : ∀ a : V, ∃ z : V, ∀ x : V, E x z ↔ ∃ y, E y a ∧ E x y
  power : ∀ a : V, ∃ z : V, ∀ x : V, E x z ↔ ∀ u : V, E u x → E u a
  infinity : ∃ I : V, (∀ z : V, (∀ x : V, ¬ E x z) → E z I) ∧
    ∀ x : V, E x I → ∀ y : V, (∀ z : V, E z y ↔ z = x ∨ E z x) → E y I
  foundation : ∀ a : V, (∃ x : V, E x a) → ∃ x : V, E x a ∧ ∀ y : V, E y x → ¬ E y a
  separation : ∀ (p : NamedFormula) (s : Nat → V) (label : Nat) (A : V),
    ∃ B : V, ∀ y : V, E y B ↔ E y A ∧ eval E (assign s label y) p
  replacement : ∀ (p : NamedFormula) (s : Nat → V) (i j : Nat),
    let R (x y : V) := eval E (assign (assign s i x) j y) p
    (∀ x : V, ∃ y : V, R x y ∧ ∀ z : V, R x z → z = y) →
      ∀ A : V, ∃ B : V, ∀ y : V, E y B ↔ ∃ x : V, E x A ∧ R x y

/-- Choice as existence of a selector set for every set of disjoint nonempty sets. -/
def Choice {V : Type} (E : V → V → Prop) : Prop :=
  ∀ F : V, (∀ A : V, E A F → ∃ x, E x A) →
    (∀ A B : V, E A F → E B F → (∃ x, E x A ∧ E x B) → A = B) →
      ∃ C : V, ∀ A : V, E A F → ∃ x : V, E x C ∧ E x A ∧
        ∀ y : V, E y C → E y A → y = x

end I0451.Standalone
