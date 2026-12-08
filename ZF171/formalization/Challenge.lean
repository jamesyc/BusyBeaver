module

public import Mathlib.Computability.TuringMachine.Tape
public import Mathlib.SetTheory.ZFC.Basic

/-!
# ZF171 on the blank tape

The table is the supplied 171-state candidate with SHA-256
49f8c8288ff7166d3875938a09473964e78432e7723976d6cefc6ee37b970dd5.
Read each row at symbol zero, then one. State zero starts on the blank tape.
An undefined transition ends a computation.

The compared statements concern the literal machine, its O'Rear calibration,
and both unprovability directions in ordinary first-order ZF.
-/

@[expose] public section

namespace ZF171

structure Action (Q : Type) where
  write : Bool
  direction : Turing.Dir
  next : Q
  deriving DecidableEq

structure Configuration (Q : Type) where
  state : Q
  tape : Turing.Tape Bool

abbrev Transition (Q : Type) := Q → Bool → Option (Action Q)

def step {Q : Type} (δ : Transition Q) (c : Configuration Q) :
    Option (Configuration Q) :=
  (δ c.state c.tape.head).map fun a =>
    ⟨a.next, (c.tape.write a.write).move a.direction⟩

/-- At time zero the initial configuration is present. Once absent it stays absent. -/
def execute {Q : Type} (δ : Transition Q) (start : Configuration Q) :
    Nat → Option (Configuration Q) :=
  Nat.rec (some start) (fun _ previous => previous.bind (step δ))

end ZF171

namespace ZF171

/-- The destination bound is checked when each literal instruction is elaborated. -/
def instruction (write : Bool) (direction : Turing.Dir) (target : Nat)
    (valid : target < 171 := by decide) : Option (Action (Fin 171)) :=
  some ⟨write, direction, ⟨target, valid⟩⟩

abbrev Row := Option (Action (Fin 171)) × Option (Action (Fin 171))

def rows : Vector Row 171 :=
  ⟨#[
    (instruction true .left 170, instruction true .left 158),
    (instruction true .right 3, instruction false .left 44),
    (instruction false .right 28, instruction true .left 3),
    (instruction false .right 6, instruction false .right 5),
    (instruction true .right 27, instruction true .left 1),
    (instruction false .right 4, instruction true .left 5),
    (instruction false .right 2, instruction true .right 6),
    (instruction false .left 44, instruction true .left 7),
    (instruction false .left 7, instruction true .left 8),
    (instruction false .left 8, instruction true .left 9),
    (instruction false .left 9, instruction true .left 10),
    (instruction false .left 10, instruction true .left 11),
    (instruction false .left 11, instruction true .left 12),
    (instruction false .left 12, instruction true .left 13),
    (instruction false .left 13, instruction true .left 14),
    (instruction false .left 14, instruction true .left 15),
    (instruction false .left 15, instruction true .left 16),
    (instruction false .left 2, instruction true .left 17),
    (instruction false .left 17, instruction true .left 18),
    (instruction false .left 18, instruction true .left 19),
    (instruction false .left 19, instruction true .left 20),
    (instruction false .left 20, instruction true .left 21),
    (instruction false .left 21, instruction true .left 22),
    (instruction false .left 22, instruction true .left 23),
    (instruction false .left 23, instruction true .left 24),
    (instruction false .left 24, instruction true .left 25),
    (instruction false .left 25, instruction true .left 26),
    (instruction false .right 167, instruction true .right 27),
    (instruction true .right 29, instruction true .right 28),
    (instruction false .left 28, instruction false .right 167),
    (instruction false .right 27, instruction true .left 161),
    (instruction false .right 27, instruction true .left 32),
    (instruction false .left 106, instruction true .left 161),
    (instruction true .right 152, instruction false .left 26),
    (instruction false .right 130, instruction false .left 23),
    (instruction false .left 124, instruction true .left 43),
    (instruction false .left 166, instruction true .left 166),
    (instruction true .right 20, instruction true .left 36),
    (instruction false .left 37, instruction true .left 128),
    (instruction false .left 38, instruction true .left 164),
    (instruction false .left 144, instruction true .right 136),
    (instruction false .left 168, instruction true .left 162),
    (instruction true .right 125, instruction false .right 131),
    (instruction false .left 42, instruction false .left 22),
    (instruction true .left 1, instruction true .left 44),
    (instruction false .left 160, instruction true .left 0),
    (instruction false .left 158, instruction true .left 144),
    (instruction false .left 46, instruction true .left 45),
    (instruction false .left 149, instruction true .left 158),
    (instruction false .left 48, instruction true .left 125),
    (instruction false .left 49, instruction true .left 41),
    (instruction false .right 132, instruction true .left 168),
    (instruction false .left 57, instruction false .left 10),
    (instruction false .left 40, instruction true .left 156),
    (instruction false .left 168, instruction true .right 62),
    (instruction false .left 41, instruction true .left 54),
    (instruction false .left 146, instruction true .left 102),
    (instruction false .left 39, instruction true .right 132),
    (instruction true .right 166, instruction true .left 57),
    (instruction false .left 142, instruction true .left 39),
    (instruction false .left 155, instruction true .right 66),
    (instruction false .left 145, instruction true .left 154),
    (instruction false .left 77, instruction true .right 163),
    (instruction false .left 153, instruction true .left 156),
    (instruction false .left 60, instruction true .right 67),
    (instruction false .left 64, instruction true .left 58),
    (instruction false .left 65, instruction true .left 168),
    (instruction false .left 142, instruction true .left 137),
    (instruction false .left 146, instruction true .left 52),
    (instruction false .right 142, instruction true .left 68),
    (instruction false .left 141, instruction true .left 132),
    (instruction false .left 70, instruction true .left 141),
    (instruction false .left 71, instruction true .left 142),
    (instruction false .left 59, instruction true .left 155),
    (instruction false .left 57, instruction true .left 73),
    (instruction false .left 39, instruction true .left 64),
    (instruction false .left 165, instruction true .right 139),
    (instruction false .right 72, instruction true .left 143),
    (instruction false .right 53, instruction true .right 75),
    (instruction false .left 76, instruction true .left 155),
    (instruction false .left 79, instruction true .left 78),
    (instruction false .left 155, instruction true .right 75),
    (instruction false .left 43, instruction true .left 81),
    (instruction false .left 47, instruction true .left 82),
    (instruction false .left 83, instruction true .left 138),
    (instruction false .left 163, instruction true .left 62),
    (instruction false .left 85, instruction true .left 74),
    (instruction false .left 86, instruction true .left 72),
    (instruction false .left 87, instruction true .left 138),
    (instruction false .left 88, instruction true .left 151),
    (instruction false .left 89, instruction true .left 66),
    (instruction false .left 90, instruction true .left 63),
    (instruction false .left 91, instruction true .left 61),
    (instruction false .left 92, instruction true .right 151),
    (instruction false .left 93, instruction true .left 56),
    (instruction false .left 94, instruction true .left 157),
    (instruction false .left 95, instruction true .left 55),
    (instruction false .left 96, instruction true .left 53),
    (instruction false .left 97, instruction false .left 22),
    (instruction false .left 50, instruction true .left 98),
    (instruction true .right 133, instruction true .left 99),
    (instruction false .left 100, instruction false .left 22),
    (instruction false .left 130, instruction true .right 140),
    (instruction false .left 102, instruction true .left 101),
    (instruction false .left 103, instruction true .left 136),
    (instruction false .right 118, instruction true .left 104),
    (instruction false .left 105, instruction true .left 121),
    (instruction true .right 107, instruction false .left 28),
    (instruction true .right 107, instruction true .left 133),
    (instruction false .left 108, instruction false .right 26),
    (instruction true .right 33, instruction true .left 109),
    (instruction false .left 108, instruction true .left 124),
    (instruction false .left 160, instruction true .left 33),
    (instruction true .right 9, instruction false .right 21),
    (instruction false .left 135, instruction false .right 19),
    (instruction false .left 116, instruction false .left 40),
    (instruction true .left 14, instruction true .left 117),
    (instruction false .left 118, instruction false .left 119),
    (instruction false .left 42, instruction false .right 26),
    (instruction true .right 107, instruction true .right 110),
    (none, instruction true .left 158),
    (instruction false .left 78, instruction true .left 120),
    (instruction false .left 135, instruction false .left 21),
    (instruction false .left 133, instruction true .left 122),
    (instruction true .right 134, instruction true .right 130),
    (instruction true .left 16, instruction false .left 20),
    (instruction false .left 125, instruction true .left 33),
    (instruction true .left 26, instruction true .left 126),
    (instruction false .left 127, instruction false .left 10),
    (instruction false .left 113, instruction true .right 39),
    (instruction false .left 144, instruction true .left 118),
    (instruction false .right 12, instruction true .right 4),
    (instruction false .left 166, instruction true .left 56),
    (instruction true .right 131, instruction true .right 112),
    (instruction false .right 14, instruction true .right 27),
    (instruction true .right 125, instruction true .left 112),
    (instruction false .left 162, instruction true .left 115),
    (instruction false .right 74, instruction true .left 39),
    (instruction false .left 57, instruction true .left 146),
    (instruction false .left 80, instruction true .left 150),
    (instruction false .left 49, instruction true .left 93),
    (instruction false .left 69, instruction true .right 96),
    (instruction false .left 157, instruction true .right 54),
    (instruction false .left 35, instruction true .right 168),
    (instruction true .left 15, instruction true .right 147),
    (instruction false .left 156, instruction true .left 56),
    (instruction false .left 39, instruction true .left 143),
    (instruction false .left 33, instruction true .left 34),
    (instruction false .left 58, instruction true .left 76),
    (instruction false .left 147, instruction true .left 169),
    (instruction false .left 148, instruction true .right 138),
    (instruction false .left 67, instruction true .right 138),
    (instruction false .right 15, instruction true .right 170),
    (instruction false .left 154, instruction true .right 89),
    (instruction false .left 60, instruction true .right 68),
    (instruction false .left 52, instruction true .left 169),
    (instruction false .left 51, instruction true .right 132),
    (instruction false .right 132, instruction true .right 66),
    (instruction false .left 111, instruction true .left 110),
    (instruction false .right 167, instruction true .right 167),
    (instruction true .left 16, instruction true .right 129),
    (instruction false .right 27, instruction true .left 31),
    (instruction false .left 124, instruction true .left 123),
    (instruction false .left 84, instruction true .left 139),
    (instruction false .left 113, instruction true .left 114),
    (instruction false .left 75, instruction true .left 77),
    (instruction true .right 166, instruction false .left 10),
    (instruction false .left 30, instruction true .right 159),
    (instruction false .left 39, instruction true .left 149),
    (instruction false .left 129, instruction true .left 160),
    (instruction false .left 62, instruction true .right 113)
  ], rfl⟩

/-- Lookup is total on states; `none` is reserved for an explicit undefined entry. -/
def table (q : Fin 171) (read : Bool) : Option (Action (Fin 171)) :=
  let row := rows.get q
  if read then row.2 else row.1

end ZF171

namespace ZF171

def initial : Configuration (Fin 171) :=
  ⟨0, Turing.Tape.mk₁ []⟩

def run : Nat → Option (Configuration (Fin 171)) :=
  execute table initial

def Halts : Prop := ∃ n, run n = none

end ZF171

namespace ZF171.Statement.Arithmetic
section InternalSets
variable {V : Type u} (E : V → V → Prop)
/-- The empty set has no members. -/
def Empty (a : V) : Prop := ∀ x, ¬ E x a
/-- Von Neumann successor, obtained by adjoining the set to itself. -/
def Succ (a b : V) : Prop := ∀ x, E x b ↔ E x a ∨ x = a
/-- The unordered pair of two sets, allowing equal operands. -/
def Pair (a b p : V) : Prop := ∀ x, E x p ↔ x = a ∨ x = b
/-- Kuratowski ordered pair, the set containing the singleton and unordered pair. -/
def OrderedPair (a b p : V) : Prop :=
 ∃ aa ab, Pair E a a aa ∧ Pair E a b ab ∧ Pair E aa ab p
/-- The set of ordered pairs `f` contains the pair with input `x` and output `y`. -/
def At (f x y : V) : Prop := ∃ p, E p f ∧ OrderedPair E x y p
/-- The function and its domain are elements of the model, not external maps. -/
def FunctionOn (f domain : V) : Prop :=
 (∀ x, E x domain → ∃ y, At E f x y ∧ ∀ z, At E f x z → z = y) ∧
 (∀ p, E p f → ∃ x y, E x domain ∧ OrderedPair E x y p)
/-- An inductive set contains the empty set and is closed under successor. -/
def Inductive (a : V) : Prop :=
 (∃ z, Empty E z ∧ E z a) ∧ ∀ x, E x a → ∃ y, Succ E x y ∧ E y a
/-- The least inductive set in the model. -/
def Omega (w : V) : Prop :=
 Inductive E w ∧ ∀ a, Inductive E a → ∀ x, E x w → E x a
/-- Meaningful on actual ZF models, where a unique omega exists. -/
def NatObject (x : V) : Prop := ∃ w, Omega E w ∧ E x w
/-- The model’s value of an external numeral, built by finitely many successors. -/
def Numeral : Nat → V → Prop
 | 0, x => Empty E x
 | n + 1, x => ∃ y, Numeral n y ∧ Succ E y x
/-- Internal finite recursion, including nonstandard finite lengths. -/
def Add (a b c : V) : Prop :=
 NatObject E a ∧ NatObject E b ∧ NatObject E c ∧
 ∃ z domain f, Empty E z ∧ Succ E b domain ∧ FunctionOn E f domain ∧
 At E f z a ∧ At E f b c ∧
 (∀ i x, E i domain → At E f i x → NatObject E x) ∧
 ∀ i, E i b → ∃ j x y, Succ E i j ∧ At E f i x ∧ At E f j y ∧ Succ E x y
/-- Multiplication defined by finite recursion over the model’s naturals. -/
def Mul (a b c : V) : Prop :=
 NatObject E a ∧ NatObject E b ∧ NatObject E c ∧
 ∃ z domain f, Empty E z ∧ Succ E b domain ∧ FunctionOn E f domain ∧
 At E f z z ∧ At E f b c ∧
 (∀ i x, E i domain → At E f i x → NatObject E x) ∧
 ∀ i, E i b → ∃ j x y, Succ E i j ∧ At E f i x ∧ At E f j y ∧ Add E x a y
/-- y = bit + 2*x, using arithmetic internal to the set model. -/
def BitCons (bit : Bool) (x y : V) : Prop :=
 ∃ b two twice, Numeral E (if bit then 1 else 0) b ∧ Numeral E 2 two ∧
 Mul E two x twice ∧ Add E b twice y

end InternalSets
end ZF171.Statement.Arithmetic

namespace ZF171.Statement.Theory
/-- First-order set-language formulas with de Bruijn variable indices. -/
inductive Formula where
 | bot : Formula
 | mem : Nat → Nat → Formula
 | eq : Nat → Nat → Formula
 | and : Formula → Formula → Formula
 | or : Formula → Formula → Formula
 | imp : Formula → Formula → Formula
 | all : Formula → Formula
 | ex : Formula → Formula
 deriving DecidableEq, Repr

/-- Extend a renaming under a binder, keeping the new bound variable fixed. -/
def lift (σ : Nat → Nat) : Nat → Nat
 | 0 => 0
 | n+1 => σ n + 1

/-- Rename free indices, lifting the index map under quantifiers. -/
def rename (σ : Nat → Nat) : Formula → Formula
 | .bot => .bot
 | .mem i j => .mem (σ i) (σ j)
 | .eq i j => .eq (σ i) (σ j)
 | .and a b => .and (rename σ a) (rename σ b)
 | .or a b => .or (rename σ a) (rename σ b)
 | .imp a b => .imp (rename σ a) (rename σ b)
 | .all a => .all (rename (lift σ) a)
 | .ex a => .ex (rename (lift σ) a)


/-- Make room for one new variable by increasing every free index. -/
def shift (a:Formula) := rename Nat.succ a
/-- Replace variable zero by `t` and remove its old position from the index space. -/
def substMap (t:Nat) : Nat→Nat | 0=>t | n+1=>n
/-- Instantiate a binder’s body with variable `t`. -/
def subst (t:Nat) (a:Formula) := rename (substMap t) a

/-- Free indices below the bound. -/
def Bound : Formula → Nat → Prop
  | .bot, _ => True
  | .mem i j, n => i < n ∧ j < n
  | .eq i j, n => i < n ∧ j < n
  | .and p q, n => Bound p n ∧ Bound q n
  | .or p q, n => Bound p n ∧ Bound q n
  | .imp p q, n => Bound p n ∧ Bound q n
  | .all p, n => Bound p (n+1)
  | .ex p, n => Bound p (n+1)


universe u
/-- Interpretation of a de Bruijn assignment after pushing an eigenvariable. -/
def pushValue {α : Type u} (s : Nat → α) (x : α) : Nat → α
  | 0 => x
  | n + 1 => s n

/-- Truth of the formula in a membership structure under a variable assignment. -/
def eval {α : Type u} (mem : α → α → Prop) : Formula → (Nat → α) → Prop
  | .bot, _ => False
  | .mem i j, s => mem (s i) (s j)
  | .eq i j, s => s i = s j
  | .and p q, s => eval mem p s ∧ eval mem q s
  | .or p q, s => eval mem p s ∨ eval mem q s
  | .imp p q, s => eval mem p s → eval mem q s
  | .all p, s => ∀ x, eval mem p (pushValue s x)
  | .ex p, s => ∃ x, eval mem p (pushValue s x)


/-- Finite list of assumptions for a natural-deduction judgement. -/
abbrev Context := List Formula

/-- Every formula in the first context occurs in the second. -/
def ContextSub (Γ Δ : Context) : Prop := ∀ a, a ∈ Γ → a ∈ Δ
/-- A deduction judgement, either a sequent or a disjunction case split. -/
inductive Row where
 | seq : Context → Formula → Row
 | branches : Context → Formula → Formula → Formula → Row
 deriving DecidableEq, Repr


/-- Lift every assumption across a newly introduced variable. -/
def shiftContext (Γ:Context):=Γ.map shift

/-- Classical first-order natural deduction, with explicit equality rules and eigenvariables. -/
inductive ND : Row → Prop where
 | ctx {Γ a} : a ∈ Γ → ND (.seq Γ a)
 | pc (Γ a b) : ND (.seq Γ (.imp (.imp (.imp a b) a) a))
 | ii {Γ a b} : ND (.seq (a :: Γ) b) → ND (.seq Γ (.imp a b))
 | ie {Γ a b} : ND (.seq Γ (.imp a b)) → ND (.seq Γ a) → ND (.seq Γ b)
 | exp {Γ a} : ND (.seq Γ .bot) → ND (.seq Γ a)
 | ci {Γ a b} : ND (.seq Γ a) → ND (.seq Γ b) → ND (.seq Γ (.and a b))
 | ce1 {Γ a b} : ND (.seq Γ (.and a b)) → ND (.seq Γ a)
 | ce2 {Γ a b} : ND (.seq Γ (.and a b)) → ND (.seq Γ b)
 | di1 {Γ a b} : ND (.seq Γ a) → ND (.seq Γ (.or a b))
 | di2 {Γ a b} : ND (.seq Γ b) → ND (.seq Γ (.or a b))
 | branchPair {Γ a b c} : ND (.seq (a :: Γ) c) → ND (.seq (b :: Γ) c) → ND (.branches Γ a b c)
 | de {Γ a b c} : ND (.seq Γ (.or a b)) → ND (.branches Γ a b c) → ND (.seq Γ c)
 | wk {Γ Δ a} : ContextSub Γ Δ → ND (.seq Γ a) → ND (.seq Δ a)
 | allI {Γ a} : ND (.seq (shiftContext Γ) a) → ND (.seq Γ (.all a))
 | allE {Γ a} (t : Nat) : ND (.seq Γ (.all a)) → ND (.seq Γ (subst t a))
 | exI {Γ a} (t : Nat) : ND (.seq Γ (subst t a)) → ND (.seq Γ (.ex a))
 | exE {Γ a c} : ND (.seq Γ (.ex a)) → ND (.seq (a :: shiftContext Γ) (shift c)) → ND (.seq Γ c)


/-- Equality reflexivity. -/
def fixedRefl : Formula := (.all (.eq 0 0))

/-- Equality symmetry. -/
def fixedSym : Formula := (.all (.all (.imp (.eq 1 0) (.eq 0 1))))

/-- Equality transitivity. -/
def fixedTrans : Formula := (.all (.all (.all (.imp (.eq 2 1) (.imp (.eq 1 0) (.eq 2 0))))))

/-- Membership respects equality in both arguments. -/
def fixedEqElem : Formula := (.all (.all (.all (.all (.imp (.eq 3 1) (.imp (.eq 2 0) (.imp (.mem 3 2) (.mem 1 0))))))))

/-- Extensionality. -/
def fixedExt : Formula := (.all (.all (.imp (.all (.imp (.mem 0 2) (.mem 0 1))) (.imp (.all (.imp (.mem 0 1) (.mem 0 2))) (.eq 1 0)))))

/-- Empty set. -/
def fixedEmpty : Formula := (.ex (.all (.imp (.mem 0 1) (.bot))))

/-- Pairing. -/
def fixedPair : Formula := (.all (.all (.ex (.all (.and (.imp (.mem 0 1) (.or (.eq 0 3) (.eq 0 2))) (.imp (.or (.eq 0 3) (.eq 0 2)) (.mem 0 1)))))))

/-- Union. -/
def fixedUnion : Formula := (.all (.ex (.all (.and (.imp (.mem 0 1) (.ex (.and (.mem 0 3) (.mem 1 0)))) (.imp (.ex (.and (.mem 0 3) (.mem 1 0))) (.mem 0 1))))))

/-- Power set. -/
def fixedPower : Formula := (.all (.ex (.all (.and (.imp (.mem 0 1) (.all (.imp (.mem 0 1) (.mem 0 3)))) (.imp (.all (.imp (.mem 0 1) (.mem 0 3))) (.mem 0 1))))))

/-- Existence of the least inductive set. -/
def fixedOmega : Formula := (.ex (.and (.and (.ex (.and (.all (.imp (.mem 0 1) (.bot))) (.mem 0 1))) (.all (.imp (.mem 0 1) (.ex (.and (.all (.and (.imp (.mem 0 1) (.or (.mem 0 2) (.eq 0 2))) (.imp (.or (.mem 0 2) (.eq 0 2)) (.mem 0 1)))) (.mem 0 2)))))) (.all (.imp (.and (.ex (.and (.all (.imp (.mem 0 1) (.bot))) (.mem 0 1))) (.all (.imp (.mem 0 1) (.ex (.and (.all (.and (.imp (.mem 0 1) (.or (.mem 0 2) (.eq 0 2))) (.imp (.or (.mem 0 2) (.eq 0 2)) (.mem 0 1)))) (.mem 0 2)))))) (.all (.imp (.mem 0 2) (.mem 0 1)))))))

/-- Foundation. -/
def fixedFoundation : Formula := (.all (.imp (.ex (.mem 0 1)) (.ex (.and (.mem 0 1) (.all (.imp (.mem 0 1) (.imp (.mem 0 2) (.bot))))))))


/-- Biconditional as the conjunction of the two implications. -/
def sourceIff (a b : Formula) := Formula.and (.imp a b) (.imp b a)
/-- For each set, a subset contains exactly those members satisfying the body. -/
def separationFormula (body : Formula) := Formula.all (.ex (.all
 (sourceIff (.mem 0 1) (.and (.mem 0 2) body))))
/-- There is exactly one output for each input in the domain set. -/
def functionalityFormula (a b : Formula) := Formula.all (.all (.all
 (.imp a (.imp b (.eq 1 0)))))
/-- A functional property on a set has a set of output values. -/
def replacementFormula (a b c : Formula) := Formula.imp (functionalityFormula a b)
 (.all (.ex (.all (sourceIff (.mem 0 1) (.ex (.and (.mem 0 3) c))))))
/-- Bind the stated number of variables with universal quantifiers. -/
def allPrefix : Nat → Formula → Formula
 | 0, a => a
 | n+1, a => .all (allPrefix n a)

/-- Put the separation element in the innermost slot and shift parameters past the set variables. -/
def sepIndex (i : Nat) := if i=0 then 0 else i+2
/-- Place the replacement input and output under the existence binders. -/
def repAIndex (i : Nat) := if i=0 then 2 else if i=1 then 1 else i+1
/-- Place the replacement input and output under the uniqueness binders. -/
def repBIndex (i : Nat) := if i=0 then 2 else if i=1 then 0 else i+1
/-- Place the replacement input and output under the image-set binders. -/
def repCIndex (i : Nat) := if i=0 then 0 else if i=1 then 1 else i+2

/-- Close the separation instance over all of its parameters. -/
def separationSchema (n : Nat) (phi : Formula) := allPrefix n (separationFormula (rename sepIndex phi))
/-- Close the replacement instance over all of its parameters. -/
def replacementSchema (n : Nat) (phi : Formula) := allPrefix n
 (replacementFormula (rename repAIndex phi) (rename repBIndex phi) (rename repCIndex phi))


/-- All fixed axioms, including logical equality, omega, and foundation. -/
def FixedAxiom (p:Formula):Prop:=
 p=fixedRefl ∨ p=fixedSym ∨ p=fixedTrans ∨ p=fixedEqElem ∨ p=fixedExt ∨
 p=fixedEmpty ∨ p=fixedPair ∨ p=fixedUnion ∨ p=fixedPower ∨ p=fixedOmega ∨ p=fixedFoundation
/-- Full standard schemas, with arbitrary finite parameter lists. -/
def Axiom (p:Formula):Prop:= FixedAxiom p ∨
 (∃ n body,Bound body (n+1) ∧ p=separationSchema n body) ∨
 (∃ n body,Bound body (n+2) ∧ p=replacementSchema n body)
/-- A finite list of ZF axioms derives the formula in classical first-order logic. -/
def Provable (p:Formula):Prop:=∃Γ:Context,(∀q,q∈Γ→Axiom q) ∧ ND (.seq Γ p)
/-- The ZF axioms do not derive falsity. -/
def Consistent:Prop:=¬Provable .bot
/-- The formula has no free variables. -/
def Closed (p:Formula):Prop:=Bound p 0
/-- Negation as implication to falsity. -/
def Neg (p:Formula):Formula:=.imp p .bot
/-- Nonemptiness is separately required at every quantified model use. -/
def Model {V:Type u} (E:V→V→Prop):Prop:=∀p,Axiom p→∀s:Nat→V,eval E p s
end ZF171.Statement.Theory

namespace ZF171.Statement.Theory
/-- Arithmetic terms in the language of zero, one, addition and multiplication. -/
inductive ArithTerm where
 | zero | one
 | var (index:Nat)
 | add (left right:ArithTerm)
 | mul (left right:ArithTerm)
/-- Arithmetic formula syntax with bounded quantifiers and unbounded existential quantification. -/
inductive SigmaFormula where
 | atom (left right:ArithTerm) (equality positive:Bool)
 | conj (left right:SigmaFormula)
 | disj (left right:SigmaFormula)
 | exists_ (body:SigmaFormula)
 | forallLt (bound:ArithTerm) (body:SigmaFormula)
/-- All free term variables lie below the index bound. -/
def ArithTerm.bound : ArithTerm→Nat→Prop
 | .zero,_ | .one,_=>True
 | .var i,n=>i<n
 | .add p q,n | .mul p q,n=>p.bound n ∧ q.bound n
/-- All free formula variables lie below the index bound. -/
def SigmaFormula.bound : SigmaFormula→Nat→Prop
 | .atom p q _ _,n=>p.bound n ∧ q.bound n
 | .conj p q,n | .disj p q,n=>p.bound n ∧ q.bound n
 | .exists_ p,n=>p.bound (n+1)
 | .forallLt t p,n=>t.bound n ∧ p.bound (n+1)
/-- Evaluate in standard arithmetic. -/
def ArithTerm.natValue : ArithTerm→(Nat→Nat)→Nat
 | .zero,_=>0 | .one,_=>1 | .var i,s=>s i
 | .add p q,s=>p.natValue s+q.natValue s
 | .mul p q,s=>p.natValue s*q.natValue s
/-- Evaluate in standard arithmetic. -/
def SigmaFormula.natEval : SigmaFormula→(Nat→Nat)→Prop
 | .atom p q eq pos,s=>
   let P:=if eq then p.natValue s=q.natValue s else p.natValue s<q.natValue s
   if pos then P else ¬P
 | .conj p q,s=>p.natEval s ∧ q.natEval s
 | .disj p q,s=>p.natEval s ∨ q.natEval s
 | .exists_ p,s=>∃x:Nat,p.natEval (pushValue s x)
 | .forallLt b p,s=>∀x:Nat,x<b.natValue s→p.natEval (pushValue s x)
open ZF171.Statement.Arithmetic
/-- Fully relational evaluation, including arithmetic internal to a ZF model. -/
def ArithTerm.graph {V:Type u} (E:V→V→Prop):ArithTerm→(Nat→V)→V→Prop
 | .zero,_,z=>Numeral E 0 z
 | .one,_,z=>Numeral E 1 z
 | .var i,s,z=>NatObject E z ∧ z=s i
 | .add p q,s,z=>∃a b,p.graph E s a ∧ q.graph E s b ∧ Add E a b z
 | .mul p q,s,z=>∃a b,p.graph E s a ∧ q.graph E s b ∧ Mul E a b z
/-- Evaluate the formula in the naturals of a membership model. -/
def SigmaFormula.internalEval {V:Type u} (E:V→V→Prop):SigmaFormula→(Nat→V)→Prop
 | .atom p q eq pos,s=>∃a b,p.graph E s a ∧ q.graph E s b ∧
   (if pos then (if eq then a=b else E a b) else ¬(if eq then a=b else E a b))
 | .conj p q,s=>p.internalEval E s ∧ q.internalEval E s
 | .disj p q,s=>p.internalEval E s ∨ q.internalEval E s
 | .exists_ p,s=>∃x:V,NatObject E x ∧ p.internalEval E (pushValue s x)
 | .forallLt b p,s=>∃bound,b.graph E s bound ∧
   ∀x:V,NatObject E x→E x bound→p.internalEval E (pushValue s x)
/-- Correct arithmetic meaning in ALL ZF models, not just well-founded or
omega-standard models. Both syntax objects are fixed finite external syntax. -/
def RepresentsArithmetic (φ:SigmaFormula) (ψ:Formula):Prop:=
 Closed ψ ∧ ∀(V:Type) (E:V→V→Prop),Nonempty V→Model E→
 ∀(s env:Nat→V),(∀i,NatObject E (env i))→(eval E ψ s ↔ φ.internalEval E env)
/-- Arithmetic Σ₁-soundness for closed formulas in the standalone syntax.
The independence target uses this predicate on the ordinary ZF deduction system. -/
def ArithmeticSigma1Sound:Prop:=
 ∀φ:SigmaFormula,φ.bound 0→∀ψ:Formula,RepresentsArithmetic φ ψ→
 Provable ψ→∀s:Nat→Nat,φ.natEval s
end ZF171.Statement.Theory

namespace ZF171.Logic
open ZF171.Statement.Theory ZF171.Statement.Arithmetic

section
variable {V : Type u} (E : V → V → Prop)

/-- The scanned cell is the low bit of the right-hand stack.
The left-hand stack starts at the left neighbour. -/
def Move (b : Bool) (a : Action (Fin 171)) (l r l' r' : V) : Prop :=
  ∃ t, BitCons E b t r ∧
    match a.direction with
    | .right => BitCons E a.write l l' ∧ r' = t
    | .left => ∃ bit : Bool, ∃ middle,
        BitCons E bit l' l ∧ BitCons E a.write t middle ∧ BitCons E bit middle r'

/-- One successful transition. The state and both half-tapes are model objects. -/
def InternalStep (q l r q' l' r' : V) : Prop :=
  ∃ i : Fin 171, ∃ b : Bool, ∃ a, table i b = some a ∧
    Numeral E i.val q ∧ Numeral E a.next.val q' ∧ Move E b a l r l' r'

/-- Read the three histories at two consecutive times and check the intervening transition. -/
def EdgeAt (qs ls rs i j : V) : Prop :=
  ∃ q l r q' l' r', At E qs i q ∧ At E ls i l ∧ At E rs i r ∧
    At E qs j q' ∧ At E ls j l' ∧ At E rs j r' ∧ InternalStep E q l r q' l' r'

/-- A model-internal blank-tape run ending at state 120 on an even right stack.
Time ranges over the model's natural numbers and all three histories belong to it. -/
def InternalHalts : Prop :=
  ∃ k dom z qs ls rs, NatObject E k ∧ Succ E k dom ∧ ZF171.Statement.Arithmetic.Empty E z ∧
    FunctionOn E qs dom ∧ FunctionOn E ls dom ∧ FunctionOn E rs dom ∧
    At E qs z z ∧ At E ls z z ∧ At E rs z z ∧
    (∀ i, E i k → ∃ j, Succ E i j ∧ EdgeAt E qs ls rs i j) ∧
    ∃ q r t, At E qs k q ∧ At E rs k r ∧ Numeral E 120 q ∧ BitCons E false t r
end

/-- A fixed finite syntax tree accurately describes the run in all first-order ZF models. -/
def RepresentsHalting (H : Formula) : Prop :=
  Closed H ∧ ∀ (V : Type) (E : V → V → Prop), Nonempty V → Model E →
    ∀ s : Nat → V, eval E H s ↔ InternalHalts E

end ZF171.Logic

namespace ConjectureMachines

/-- The Cantor pairing function $\operatorname{cantorPair}(x, y) = x + \frac{(x+y)(x+y+1)}{2}$
computed by `builtin_pair` in `zf2.nql`. -/
def cantorPair (x y : ℕ) : ℕ :=
  x + (x + y) * (x + y + 1) / 2

/-- Gödel number of the atomic equality formula $v_x = v_y$ (`weq` in `zf2.nql`). -/
def zfEq (x y : ℕ) : ℕ :=
  cantorPair (cantorPair x y) 0

/-- Gödel number of the atomic membership formula $v_x \in v_y$ (`wel` in `zf2.nql`). -/
def zfMem (x y : ℕ) : ℕ :=
  cantorPair (cantorPair x y) 1

/-- Gödel number of the implication formula $\varphi \to \psi$ (`wim` in `zf2.nql`). -/
def zfImp (φ ψ : ℕ) : ℕ :=
  cantorPair (cantorPair φ ψ) 2

/-- Gödel number of the negation formula $\neg \varphi$ (`wn` in `zf2.nql`). -/
def zfNot (φ : ℕ) : ℕ :=
  cantorPair φ 3

/-- Gödel number of the universal formula $\forall v_x\, \varphi$ (`wal` in `zf2.nql`). -/
def zfAll (x φ : ℕ) : ℕ :=
  cantorPair (cantorPair x φ) 4

/-- Gödel number of the existential abbreviation
$\exists v_x\, \varphi \equiv \neg \forall v_x \neg \varphi$ (`wex` in `zf2.nql`). -/
def zfEx (x φ : ℕ) : ℕ :=
  zfNot (zfAll x (zfNot φ))

/-- Gödel number of the conjunction abbreviation
$\varphi \land \psi \equiv \neg (\varphi \to \neg \psi)$ (`wa` in `zf2.nql`). -/
def zfAnd (φ ψ : ℕ) : ℕ :=
  zfNot (zfImp φ (zfNot ψ))

/-- Axiom scheme `B1`: $(\varphi \to \psi) \to ((\psi \to \chi) \to (\varphi \to \chi))$. -/
def axB1 (φ ψ χ : ℕ) : ℕ :=
  zfImp (zfImp φ ψ) (zfImp (zfImp ψ χ) (zfImp φ χ))

/-- Axiom scheme `B2`: $(\neg \varphi \to \varphi) \to \varphi$. -/
def axB2 (φ : ℕ) : ℕ :=
  zfImp (zfImp (zfNot φ) φ) φ

/-- Axiom scheme `B3`: $\varphi \to (\neg \varphi \to \psi)$. -/
def axB3 (φ ψ : ℕ) : ℕ :=
  zfImp φ (zfImp (zfNot φ) ψ)

/-- Axiom scheme `B4`:
$\forall v_x (\varphi \to \psi) \to (\forall v_x \varphi \to \forall v_x \psi)$. -/
def axB4 (x φ ψ : ℕ) : ℕ :=
  zfImp (zfAll x (zfImp φ ψ)) (zfImp (zfAll x φ) (zfAll x ψ))

/-- Axiom scheme `B6a`:
$(v_x = v_y \to \forall v_z\, v_x = v_y) \land (v_x \in v_y \to \forall v_z\, v_x \in v_y)$. -/
def axB6a (x y z : ℕ) : ℕ :=
  zfAnd (zfImp (zfEq x y) (zfAll z (zfEq x y))) (zfImp (zfMem x y) (zfAll z (zfMem x y)))

/-- Axiom scheme `B6b`:
$\forall v_x \forall v_y \varphi \to \forall v_y \forall v_x \varphi$. -/
def axB6b (x y φ : ℕ) : ℕ :=
  zfImp (zfAll x (zfAll y φ)) (zfAll y (zfAll x φ))

/-- Axiom scheme `B6c`: $\exists v_x \forall v_x \varphi \to \varphi$. -/
def axB6c (x φ : ℕ) : ℕ :=
  zfImp (zfEx x (zfAll x φ)) φ

/-- Axiom scheme `B7`: $\exists v_x\, v_x = v_y$. -/
def axB7 (x y : ℕ) : ℕ :=
  zfEx x (zfEq x y)

/-- Axiom scheme `B8a`: $v_x = v_y \to (v_x = v_z \to v_y = v_z)$. -/
def axB8a (x y z : ℕ) : ℕ :=
  zfImp (zfEq x y) (zfImp (zfEq x z) (zfEq y z))

/-- Axiom scheme `B8b`: $v_x = v_y \to (v_x \in v_z \to v_y \in v_z)$. -/
def axB8b (x y z : ℕ) : ℕ :=
  zfImp (zfEq x y) (zfImp (zfMem x z) (zfMem y z))

/-- Axiom scheme `B8c`: $v_x = v_y \to (v_z \in v_x \to v_z \in v_y)$. -/
def axB8c (x y z : ℕ) : ℕ :=
  zfImp (zfEq x y) (zfImp (zfMem z x) (zfMem z y))

/-- Axiom of Extensionality (`EXT`):
$\forall v_2 ((v_2 \in v_0 \to v_2 \in v_1) \land (v_2 \in v_1 \to v_2 \in v_0)) \to v_0 = v_1$. -/
def axExt : ℕ :=
  zfImp
    (zfAll 2 (zfAnd (zfImp (zfMem 2 0) (zfMem 2 1)) (zfImp (zfMem 2 1) (zfMem 2 0))))
    (zfEq 0 1)

/-- Helper formula $\exists v_3 (v_3 \in v_0 \land \forall v_1 \varphi)$ used in `axRep`. -/
def axRepRhs (φ : ℕ) : ℕ :=
  zfEx 3 (zfAnd (zfMem 3 0) (zfAll 1 φ))

/-- Axiom scheme of Replacement (`REP`):
$\forall v_3 \exists v_1 \forall v_2 (\forall v_1 \varphi \to v_2 = v_1) \to
  \exists v_1 \forall v_2 ((v_2 \in v_1 \to \exists v_3 (v_3 \in v_0 \land \forall v_1 \varphi))
    \land (\exists v_3 (v_3 \in v_0 \land \forall v_1 \varphi) \to v_2 \in v_1))$. -/
def axRep (φ : ℕ) : ℕ :=
  zfImp
    (zfAll 3 (zfEx 1 (zfAll 2 (zfImp (zfAll 1 φ) (zfEq 2 1)))))
    (zfEx 1 (zfAll 2
      (zfAnd (zfImp (zfMem 2 1) (axRepRhs φ)) (zfImp (axRepRhs φ) (zfMem 2 1)))))

/-- Axiom of Power Set (`POW`):
$\exists v_1 \forall v_2 (\forall v_3 (v_3 \in v_2 \to v_3 \in v_0) \to v_2 \in v_1)$. -/
def axPow : ℕ :=
  zfEx 1 (zfAll 2 (zfImp (zfAll 3 (zfImp (zfMem 3 2) (zfMem 3 0))) (zfMem 2 1)))

/-- Axiom of Union (`UNI`):
$\exists v_1 \forall v_2 (\exists v_3 (v_2 \in v_3 \land v_3 \in v_0) \to v_2 \in v_1)$. -/
def axUni : ℕ :=
  zfEx 1 (zfAll 2 (zfImp (zfEx 3 (zfAnd (zfMem 2 3) (zfMem 3 0))) (zfMem 2 1)))

/-- Helper singleton-characterization formula
$\forall v_1 ((v_1 \in v_2 \to v_1 = v_0) \land (v_1 = v_0 \to v_1 \in v_2))$ used in `axInf`. -/
def axInfSingleton : ℕ :=
  zfAll 1 (zfAnd (zfImp (zfMem 1 2) (zfEq 1 0)) (zfImp (zfEq 1 0) (zfMem 1 2)))

/-- Axiom of Infinity (`INF`):
$\exists v_1 (v_0 \in v_1 \land \forall v_0 (v_0 \in v_1 \to
  \exists v_2 (v_2 \in v_1 \land \forall v_1 (v_1 \in v_2 \leftrightarrow v_1 = v_0))))$. -/
def axInf : ℕ :=
  zfEx 1
    (zfAnd (zfMem 0 1)
      (zfAll 0 (zfImp (zfMem 0 1) (zfEx 2 (zfAnd (zfMem 2 1) axInfSingleton)))))

/-! ### 3a. O'Rear's `zf2.nql` Hilbert System (`ZFProvable`, `ZFInconsistent`) -/

/-- The inductive provability predicate `ZFProvable φ` of Stefan O'Rear's `zf2.nql` (and Andrew
Wade's post-`10fcf152b3` `zf2.py`) Hilbert system for Zermelo–Fraenkel set theory, combining
Tarski's substitution-free first-order system $S_2$ (`B1..B8c`, `mp`, `gen`) with the ZF axioms
(`ext`, `rep`, `pow`, `uni`, `inf`). Proved sound in Mathlib's `ZFSet.{0}` in
`Cryptids.Semantics.Zf.Soundness`. -/
inductive ZFProvable : ℕ → Prop where
  | moot : ZFProvable (zfEq 0 0)
  | mp {φ ψ : ℕ} : ZFProvable φ → ZFProvable (zfImp φ ψ) → ZFProvable ψ
  | gen (x : ℕ) {φ : ℕ} : ZFProvable φ → ZFProvable (zfAll x φ)
  | b1 (φ ψ χ : ℕ) : ZFProvable (axB1 φ ψ χ)
  | b2 (φ : ℕ) : ZFProvable (axB2 φ)
  | b3 (φ ψ : ℕ) : ZFProvable (axB3 φ ψ)
  | b4 (x φ ψ : ℕ) : ZFProvable (axB4 x φ ψ)
  | b6a (x y z : ℕ) (hxz : x ≠ z) (hzy : z ≠ y) : ZFProvable (axB6a x y z)
  | b6b (x y φ : ℕ) : ZFProvable (axB6b x y φ)
  | b6c (x φ : ℕ) : ZFProvable (axB6c x φ)
  | b7 (x y : ℕ) : ZFProvable (axB7 x y)
  | b8a (x y z : ℕ) : ZFProvable (axB8a x y z)
  | b8b (x y z : ℕ) : ZFProvable (axB8b x y z)
  | b8c (x y z : ℕ) : ZFProvable (axB8c x y z)
  | ext : ZFProvable axExt
  | rep (φ : ℕ) : ZFProvable (axRep φ)
  | pow : ZFProvable axPow
  | uni : ZFProvable axUni
  | inf : ZFProvable axInf

/-- Inconsistency of O'Rear's `ZFProvable` Hilbert system: the contradiction formula
$v_0 \in v_0$ (`zfMem 0 0 = 1`) is provable. -/
def ZFInconsistent : Prop :=
  ZFProvable (zfMem 0 0)


end ConjectureMachines

namespace ZF171
open ZF171.Statement.Theory

/-- Exact standard-run calibration to the enumerated Hilbert presentation. -/
theorem halts_iff_refutation : Halts ↔ ConjectureMachines.ZFInconsistent := by
  sorry

/-- Actual nonhalting in the Lean metatheory. -/
theorem nonhalting : ¬ Halts := by
  sorry

/-- A closed first-order sentence describes literal halting in every small ZF model.
Ordinary first-order ZF has no derivation of that sentence. -/
theorem unprovable_halting_sentence :
    ∃ H : Formula, ZF171.Logic.RepresentsHalting H ∧ ¬ Provable H := by
  sorry

/-- One fixed closed sentence describes literal blank-tape halting inside every
ZF model. Consistency rules out a proof of its negation, and arithmetic
Σ₁-soundness gives both unprovability statements for the same sentence. -/
theorem two_sided_independence :
    ∃ H : Formula, ZF171.Logic.RepresentsHalting H ∧
      (Consistent → ¬ Provable (Neg H)) ∧
      (ArithmeticSigma1Sound → ¬ Provable H ∧ ¬ Provable (Neg H)) := by
  sorry

end ZF171
