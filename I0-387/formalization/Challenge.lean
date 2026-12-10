module
public import Std

/-! Conditional independence for the literal I0-387 machine in ZFC + I₀.

A binary, two-way-infinite tape. Each side of the head is a stack of
bits encoded little-endian. The omitted high bits of either stack are all
zero. The left stack starts immediately to the left of the head, and the
right stack starts at the head. -/

@[expose] public section
namespace I0451

/-- Rows are base-2048 digits, ordered by state and read bit starting
with the least significant digit. Zero means no row. A move is a digit
`1 + 4*q + 2*d + b`, writing bit `b` and entering state `q`.
Direction `d = 1` moves right. -/
abbrev Table := Nat

structure Config where
  state : Nat
  left : Nat
  right : Nat
  deriving DecidableEq, Repr

def bit (n : Nat) : Bool := n % 2 == 1

def push (b : Bool) (tail : Nat) : Nat := b.toNat + 2 * tail

def digit (table : Table) (index : Nat) : Nat :=
  table / 2048 ^ index % 2048

def row (table : Table) (q : Nat) (read : Bool) : Nat :=
  digit table (2 * q + read.toNat)

/-- Apply a known transition code to the current tape. -/
def move (code : Nat) (left right : Nat) : Config :=
  if bit (code / 2) then
    ⟨code / 4, push (bit code) left, right / 2⟩
  else
    ⟨code / 4, left / 2, push (bit left) (push (bit code) (right / 2))⟩

def step (table : Table) (c : Config) : Option Config :=
  match row table c.state (bit c.right) with
  | 0 => none
  | code + 1 => some (move code c.left c.right)

def run (table : Table) : Nat → Config → Option Config
  | 0, c => some c
  | k + 1, c => (step table c).bind (run table k)

def blank (state : Nat) : Config := ⟨state, 0, 0⟩

/-- A run halts when it reaches the first configuration with no next move. -/
def Halts (table : Table) (initial : Config) : Prop :=
  ∃ n c, run table n initial = some c ∧ step table c = none

end I0451

namespace I0_387

/-- The 774 rows of `data/I0-387.tm` in the base-2048 encoding above. -/
def machine : I0451.Table :=
  0x13e60753180ef45ff5c17eefc32f6417cef84133d97add8517bc89cd9c5df3d80ee505379a176e3e4ff7a90ee940aeb696dc345d7ba819ee842315172cf04e39f084ee4423b8897ee05bb7a96dd2c20fb6508ed84477c559dd6427b5969d225a334940e14597b4166ecc4230710ceca20fa2c0beae58f34880d2c063af881d3858ba393de7202319e70ac410b7c560eb857faf55dcd243bae872eb856bad08c4b2533aa958dd81dbac156cf603792955d1051587882d462574702dddc2875e9545a854f6b952c91d4793842c5a0b3a894fe6c5134694ee9b3b707932db103ba694be9652716942c2c0a3a4947e8e51751818e1a513a201ae86507a093fd303597a13ecf64af9f0e7ccc4f34c13bc6d86e9d84ad0a1d52c939e724df9b935e6a4cf99917e644c39800dc4f9c297824cb44bb9712cdae4af9590ce5425784865d2e0ab688eac561d73a872e5219f3b0d6cd249d51926dec49768857e2648f91897e442679091fc1247b8f11cdba46f8d919e3245f08716e2c45324f13e264458890fe1e437404f261a2d14b856d3a197860b7c842d72110ae131d784907e0e2d33a067c5c19f6a4eedde2ab760c9e0c0ab82102e0401315100e003fb7f0fcdf83eb186f9df23df7b829ddc3d7440f4d783cf798f1ce635b788efd300b36c8d6dde19b4b873ddc3b3510ebd391cf6a0eac18357750e8dd039b5c8e5dca11617073c543276b075cd2053720e2dc4383186dfdbe3776e8dbdb63676c8aadb033b6b4d54f62f76a873da834b690d0da033b6682dce0b2b650c8d7031f63812d8c313620c2d84303600bed7c2f35e0bad742e322c0156b2d1438b3c9a2cb590b0d602bb570acc8b2ad2c094cd219f55872d542a31c64595029b22ca454428f518a1d4206e5003448b27515029c1802f3482ad3926d49c45421a6b4d182c360b309859c8b2614c096cf62574a881cda24e49891c4f8570c029d2223f22c8e4181a346c8c5040af3402bd180ab1502b8fe2293ec6051406e44983d0f21922c8542a16b17084d040ab42018d0620b410804d21ff1602bd979540b85f8fc9f536c2e8bb9ba0867ccf81eb22c794f20cb3bc764ec1d33a072ce414532049c879c2380358de1b52a652c7f8822f06d0d81ab22c694688df09c6405c1a33402b8cd1951a664caa18f13e3ec638f20ee35c6398b14661c9e10f27060c6391030024cbe1162504ec920d32405dcba06e22c5b4b616722030c181632c056c7615720054c7e04300853ca606e29039ca213f1a64f07213713e4c86e0c72604a86a0fb1a027c6392819048c6211f08646c8a8ba0a844c540af21e2b8851051e040c520e31403fc7d8f718e3cc770a01d839c718df1b635c698d019812c638c40f028c600b71741b8180b71682b8560a715018c518a013825c4a08f1181ec440831001ec220770e81b8360670c817c2e0570a813c260470860fc1d0350680bc1602704807c0e0175b803c8b00f22c024638fa

def blank : I0451.Config := I0451.blank 0

/-- Halting from state zero on the all-zero tape. -/
def blankHalts : Prop := I0451.Halts machine blank

end I0_387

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

namespace I0_387.Standalone
open I0451.Logic (NamedFormula)
open I0451.Standalone

/-- The proper ultrapower formulation of I₀. Its elementary map acts
on L(V_{λ+1}), moves an ordinal below λ, and has its V_λ restriction
in L(V_{λ+1}). -/
def i0Axiom : NamedFormula := by sorry

/-- The Σ₁ sentence asserting a finite halting run of the literal machine. -/
def haltingArithmetic : SigmaFormula := by sorry

abbrev Models {V : Type} (E : V → V → Prop) : Prop :=
  Model E ∧ Choice E ∧ ∀ env, eval E env i0Axiom

/-- Provability in ZFC + I₀, expressed by validity in its membership
models via ordinary first-order completeness. -/
abbrev Provable (sentence : NamedFormula) : Prop :=
  ∀ (V : Type) (E : V → V → Prop), Nonempty V → Models E → ∀ env, eval E env sentence

def RepresentsArithmetic (p : SigmaFormula) (φ : NamedFormula) : Prop :=
  p.bound 0 ∧ φ.freeLabels = [] ∧
    ∀ (V : Type) (E : V → V → Prop), Nonempty V → Model E →
      ∀ env values : Nat → V, (∀ i, NatObject E (values i)) →
        (eval E env φ ↔ p.internalEval E values)

abbrev SigmaOneSound : Prop :=
  ∀ (p : SigmaFormula) (φ : NamedFormula), RepresentsArithmetic p φ →
    Provable φ → ∀ env : Nat → Nat, p.natEval env

/-- Consistency gives actual nonhalting and the unprovability of
nonhalting. Arithmetic Σ₁ soundness gives independence. -/
abbrev ExactClaim : Prop :=
  (∀ env : Nat → Nat, haltingArithmetic.natEval env ↔ blankHalts) ∧
    ∃ h : NamedFormula, RepresentsArithmetic haltingArithmetic h ∧
      ((¬Provable .falsity) → (¬blankHalts) ∧ (¬Provable (.imp h .falsity))) ∧
      (SigmaOneSound → (¬Provable h) ∧ (¬Provable (.imp h .falsity)))

end I0_387.Standalone

namespace I0_387.Standalone

theorem exactClaim : ExactClaim := by
  sorry

end I0_387.Standalone
