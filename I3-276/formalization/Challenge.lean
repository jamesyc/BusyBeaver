module
public import Std
@[expose] public section

/-! Standalone statement for the exact I3-276 machine. -/

namespace PalomarI3380

/-- Each natural encodes one side of the tape, with the closest bit least
significant. The scanned cell is the least significant bit of `right`. -/
structure Configuration where
  state : Nat
  left : Nat
  right : Nat
  deriving DecidableEq, Repr

def blank : Configuration := ⟨0, 0, 0⟩

/-- Rows are ordered by working state, then by read bit. Each 11-bit row
stores `4 * next + 2 * write + direction`, with right = 1. Packing permits
constant-index arithmetic lookup during kernel replay. -/
structure Machine where
  workingStates : Nat
  packedRows : Nat

def Machine.row (m : Machine) (state read : Nat) : Nat :=
  (m.packedRows >>> (11 * (2 * state + read))) % 2048

def step (m : Machine) (c : Configuration) : Option Configuration :=
  if m.workingStates ≤ c.state then none else
    let row := m.row c.state (c.right % 2)
    let written := row / 2 % 2
    let next := row / 4
    let tail := c.right / 2
    if row % 2 = 1 then
      some ⟨next, 2 * c.left + written, tail⟩
    else
      some ⟨next, c.left / 2, 4 * tail + 2 * written + c.left % 2⟩

def run (m : Machine) : Nat → Configuration → Option Configuration
  | 0, c => some c
  | n + 1, c => match step m c with
    | some next => run m n next
    | none => none

end PalomarI3380

namespace PalomarI3380

/-- A terminal configuration reached after finitely many literal steps. -/
def HaltsFrom (m : Machine) (c : Configuration) : Prop :=
  ∃ n terminal, run m n c = some terminal ∧ step m terminal = none

end PalomarI3380

/-! De Bruijn syntax, proof rules, and axiom schemas for ZF.
The I3 theory adds Choice and the rank-embedding sentence. -/
namespace PalomarI3380.Logic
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

def lift (σ : Nat → Nat) : Nat → Nat
 | 0 => 0
 | n+1 => σ n + 1

def rename (σ : Nat → Nat) : Formula → Formula
 | .bot => .bot
 | .mem i j => .mem (σ i) (σ j)
 | .eq i j => .eq (σ i) (σ j)
 | .and a b => .and (rename σ a) (rename σ b)
 | .or a b => .or (rename σ a) (rename σ b)
 | .imp a b => .imp (rename σ a) (rename σ b)
 | .all a => .all (rename (lift σ) a)
 | .ex a => .ex (rename (lift σ) a)


def shift (a:Formula) := rename Nat.succ a
def substMap (t:Nat) : Nat→Nat | 0=>t | n+1=>n
def subst (t:Nat) (a:Formula) := rename (substMap t) a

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

def eval {α : Type u} (mem : α → α → Prop) : Formula → (Nat → α) → Prop
  | .bot, _ => False
  | .mem i j, s => mem (s i) (s j)
  | .eq i j, s => s i = s j
  | .and p q, s => eval mem p s ∧ eval mem q s
  | .or p q, s => eval mem p s ∨ eval mem q s
  | .imp p q, s => eval mem p s → eval mem q s
  | .all p, s => ∀ x, eval mem p (pushValue s x)
  | .ex p, s => ∃ x, eval mem p (pushValue s x)


abbrev Context := List Formula

def ContextSub (Γ Δ : Context) : Prop := ∀ a, a ∈ Γ → a ∈ Δ
inductive Row where
 | seq : Context → Formula → Row
 | branches : Context → Formula → Formula → Formula → Row
 deriving DecidableEq, Repr


def shiftContext (Γ:Context):=Γ.map shift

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


def fixedRefl : Formula := (.all (.eq 0 0))

def fixedSym : Formula := (.all (.all (.imp (.eq 1 0) (.eq 0 1))))

def fixedTrans : Formula := (.all (.all (.all (.imp (.eq 2 1) (.imp (.eq 1 0) (.eq 2 0))))))

def fixedEqElem : Formula := (.all (.all (.all (.all (.imp (.eq 3 1) (.imp (.eq 2 0) (.imp (.mem 3 2) (.mem 1 0))))))))

def fixedExt : Formula := (.all (.all (.imp (.all (.imp (.mem 0 2) (.mem 0 1))) (.imp (.all (.imp (.mem 0 1) (.mem 0 2))) (.eq 1 0)))))

def fixedEmpty : Formula := (.ex (.all (.imp (.mem 0 1) (.bot))))

def fixedPair : Formula := (.all (.all (.ex (.all (.and (.imp (.mem 0 1) (.or (.eq 0 3) (.eq 0 2))) (.imp (.or (.eq 0 3) (.eq 0 2)) (.mem 0 1)))))))

def fixedUnion : Formula := (.all (.ex (.all (.and (.imp (.mem 0 1) (.ex (.and (.mem 0 3) (.mem 1 0)))) (.imp (.ex (.and (.mem 0 3) (.mem 1 0))) (.mem 0 1))))))

def fixedPower : Formula := (.all (.ex (.all (.and (.imp (.mem 0 1) (.all (.imp (.mem 0 1) (.mem 0 3)))) (.imp (.all (.imp (.mem 0 1) (.mem 0 3))) (.mem 0 1))))))

def fixedOmega : Formula := (.ex (.and (.and (.ex (.and (.all (.imp (.mem 0 1) (.bot))) (.mem 0 1))) (.all (.imp (.mem 0 1) (.ex (.and (.all (.and (.imp (.mem 0 1) (.or (.mem 0 2) (.eq 0 2))) (.imp (.or (.mem 0 2) (.eq 0 2)) (.mem 0 1)))) (.mem 0 2)))))) (.all (.imp (.and (.ex (.and (.all (.imp (.mem 0 1) (.bot))) (.mem 0 1))) (.all (.imp (.mem 0 1) (.ex (.and (.all (.and (.imp (.mem 0 1) (.or (.mem 0 2) (.eq 0 2))) (.imp (.or (.mem 0 2) (.eq 0 2)) (.mem 0 1)))) (.mem 0 2)))))) (.all (.imp (.mem 0 2) (.mem 0 1)))))))

def fixedFoundation : Formula := (.all (.imp (.ex (.mem 0 1)) (.ex (.and (.mem 0 1) (.all (.imp (.mem 0 1) (.imp (.mem 0 2) (.bot))))))))


def sourceIff (a b : Formula) := Formula.and (.imp a b) (.imp b a)
def separationFormula (body : Formula) := Formula.all (.ex (.all
 (sourceIff (.mem 0 1) (.and (.mem 0 2) body))))
def functionalityFormula (a b : Formula) := Formula.all (.all (.all
 (.imp a (.imp b (.eq 1 0)))))
def replacementFormula (a b c : Formula) := Formula.imp (functionalityFormula a b)
 (.all (.ex (.all (sourceIff (.mem 0 1) (.ex (.and (.mem 0 3) c))))))
def allPrefix : Nat → Formula → Formula
 | 0, a => a
 | n+1, a => .all (allPrefix n a)

def sepIndex (i : Nat) := if i=0 then 0 else i+2
def repAIndex (i : Nat) := if i=0 then 2 else if i=1 then 1 else i+1
def repBIndex (i : Nat) := if i=0 then 2 else if i=1 then 0 else i+1
def repCIndex (i : Nat) := if i=0 then 0 else if i=1 then 1 else i+2

def separationSchema (n : Nat) (phi : Formula) := allPrefix n (separationFormula (rename sepIndex phi))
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
def Provable (p:Formula):Prop:=∃Γ:Context,(∀q,q∈Γ→Axiom q) ∧ ND (.seq Γ p)
def Consistent:Prop:=¬Provable .bot
def Closed (p:Formula):Prop:=Bound p 0
def Neg (p:Formula):Formula:=.imp p .bot
/-- Nonemptiness is separately required at every quantified model use. -/
def Model {V:Type} (E:V→V→Prop):Prop:=∀p,Axiom p→∀s:Nat→V,eval E p s
end PalomarI3380.Logic

namespace PalomarI3380.Logic.Internal

/-! A run is a function graph indexed by the model's finite ordinals. -/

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
structure Configuration (V : Type) where
  state : V
  left : V
  right : V

/-- Triple `(state, (left, right))` of internal natural numbers. -/
def ConfigurationCode (c : Configuration V) (code : V) : Prop :=
  NatObject E c.state ∧ NatObject E c.left ∧ NatObject E c.right ∧
    ∃ tapes, OrderedPair E c.left c.right tapes ∧ OrderedPair E c.state tapes code

def Move (read write right : Bool) (next : Nat) (s t : Configuration V) : Prop :=
  ∃ tail, BitCons E read tail s.right ∧ Numeral E next t.state ∧
    if right then BitCons E write s.left t.left ∧ t.right = tail
    else ∃ left head middle, BitCons E head left s.left ∧ t.left = left ∧
      BitCons E write tail middle ∧ BitCons E head middle t.right

end InternalSets
end PalomarI3380.Logic.Internal

namespace PalomarI3380.Logic

/-- Build de Bruijn formulas using levels that are fixed at their binders.
The builder's argument is the number of binders currently in scope. -/
abbrev SetFormula := Nat → Formula

namespace SetFormula

def falsity : SetFormula := fun _ => .bot
def eq (x y : Nat) : SetFormula := fun d => .eq (d - (x + 1)) (d - (y + 1))
def mem (x y : Nat) : SetFormula := fun d => .mem (d - (x + 1)) (d - (y + 1))
def both (p q : SetFormula) : SetFormula := fun d => .and (p d) (q d)
def either (p q : SetFormula) : SetFormula := fun d => .or (p d) (q d)
def implies (p q : SetFormula) : SetFormula := fun d => .imp (p d) (q d)
def neg (p : SetFormula) : SetFormula := implies p falsity
def iff (p q : SetFormula) : SetFormula := both (implies p q) (implies q p)

def every (body : Nat → SetFormula) : SetFormula := fun d => .all (body d (d + 1))
def someSet (body : Nat → SetFormula) : SetFormula := fun d => .ex (body d (d + 1))
def eachIn (domain : Nat) (body : Nat → SetFormula) : SetFormula :=
  every fun x => implies (mem x domain) (body x)
def someIn (domain : Nat) (body : Nat → SetFormula) : SetFormula :=
  someSet fun x => both (mem x domain) (body x)

def allOf : List SetFormula → SetFormula
  | [] => neg falsity
  | p :: ps => both p (allOf ps)

def anyOf : List SetFormula → SetFormula
  | [] => falsity
  | p :: ps => either p (anyOf ps)

def empty (a : Nat) : SetFormula :=
  every fun x => neg (mem x a)

def subset (a b : Nat) : SetFormula :=
  eachIn a fun x => mem x b

def successor (a b : Nat) : SetFormula :=
  every fun x => iff (mem x b) (either (mem x a) (eq x a))

def numeral : Nat → Nat → SetFormula
  | 0, a => empty a
  | n + 1, a => someSet fun b => both (numeral n b) (successor b a)

def unorderedPair (a b p : Nat) : SetFormula :=
  every fun x => iff (mem x p) (either (eq x a) (eq x b))

def orderedPair (a b p : Nat) : SetFormula :=
  someSet fun singleton => someSet fun double =>
    allOf [unorderedPair a a singleton, unorderedPair a b double, unorderedPair singleton double p]

def graphValue (graph x y : Nat) : SetFormula :=
  someIn graph fun p => orderedPair x y p

def functionOn (graph domain : Nat) : SetFormula :=
  both
    (eachIn graph fun p => someIn domain fun x => someSet fun y => orderedPair x y p)
    (eachIn domain fun x => someSet fun y =>
      both (graphValue graph x y) (every fun z => implies (graphValue graph x z) (eq z y)))

def functionInto (graph domain codomain : Nat) : SetFormula :=
  both (functionOn graph domain)
    (eachIn domain fun x => every fun y => implies (graphValue graph x y) (mem y codomain))

def inductiveSet (a : Nat) : SetFormula :=
  both (someIn a empty) (eachIn a fun x => someIn a (successor x))

def omegaSet (w : Nat) : SetFormula :=
  both (inductiveSet w) (every fun a => implies (inductiveSet a) (subset w a))

def transitive (a : Nat) : SetFormula :=
  eachIn a fun x => subset x a

def ordinal (a : Nat) : SetFormula :=
  both (transitive a) (eachIn a transitive)

/-- The cumulative hierarchy equation, starting graphValue the empty set.
At stage `b`, a set is present exactly when it is a subset of an earlier stage. -/
def hierarchy (graph domain : Nat) : SetFormula :=
  both (functionOn graph domain)
    (eachIn domain fun b => every fun stage => implies (graphValue graph b stage)
      (every fun x => iff (mem x stage)
        (someIn b fun a => someSet fun earlier => both (graphValue graph a earlier) (subset x earlier))))

def rank (height stage : Nat) : SetFormula :=
  both (ordinal height)
    (someSet fun domain => someSet fun graph =>
      allOf [successor height domain, hierarchy graph domain, graphValue graph height stage])

end SetFormula

open SetFormula in
/-- Every set of nonempty sets has a choice function. -/
def choiceAxiom : Formula :=
  (every fun family =>
    implies (eachIn family fun x => someIn x fun y => eq y y)
      (someSet fun f =>
        both (functionOn f family)
          (eachIn family fun x => every fun y => implies (graphValue f x y) (mem y x)))) 0

end PalomarI3380.Logic

namespace PalomarI3380.Logic

open SetFormula

/-- A postorder syntax row is a tagged pair of operands. The five tags
denote equality, membership, negation, conjunction and existential binding. -/
def syntaxRow (rows i : Nat) (body : Nat → Nat → Nat → SetFormula) : SetFormula :=
  someSet fun row => someSet fun tag => someSet fun operands =>
    someSet fun first => someSet fun second =>
      allOf [graphValue rows i row, orderedPair tag operands row,
        orderedPair first second operands, body tag first second]

def validRow (arity i tag first second : Nat) : SetFormula :=
  anyOf [
    allOf [numeral 0 tag, mem first arity, mem second arity],
    allOf [numeral 1 tag, mem first arity, mem second arity],
    both (numeral 2 tag) (mem first i),
    allOf [numeral 3 tag, mem first i, mem second i],
    allOf [numeral 4 tag, mem first arity, mem second i]
  ]

def syntaxCode (w arity count rows : Nat) : SetFormula :=
  allOf [mem arity w, mem count w, neg (empty count), functionOn rows count,
    eachIn count fun i => syntaxRow rows i fun tag first second =>
      allOf [mem first w, mem second w, validRow arity i tag first second]]

def agreesAway (arity old new index : Nat) : SetFormula :=
  eachIn arity fun i => implies (neg (eq i index))
    (every fun x => iff (graphValue old i x) (graphValue new i x))

def atomicTruth (relation : Nat → Nat → SetFormula) (env first second : Nat) : SetFormula :=
  someSet fun x => someSet fun y =>
    allOf [graphValue env first x, graphValue env second y, relation x y]

def rowTruth (arity stage sat env tag first second : Nat) : SetFormula :=
  anyOf [
    both (numeral 0 tag) (atomicTruth eq env first second),
    both (numeral 1 tag) (atomicTruth mem env first second),
    both (numeral 2 tag) (neg (graphValue sat first env)),
    allOf [numeral 3 tag, graphValue sat first env, graphValue sat second env],
    both (numeral 4 tag)
      (someSet fun amended =>
        allOf [functionInto amended arity stage, agreesAway arity env amended first,
          graphValue sat second amended])
  ]

/-- A truth set contains the pairs (syntax node, assignment) at which
the finite formula is true. The recursion ranges over the model's own
natural numbers and function graphs. -/
def truthSet (arity count rows stage sat : Nat) : SetFormula :=
  eachIn count fun i => every fun env => implies (functionInto env arity stage)
    (syntaxRow rows i fun tag first second =>
      iff (graphValue sat i env) (rowTruth arity stage sat env tag first second))

def mappedAssignment (arity embedding source target : Nat) : SetFormula :=
  eachIn arity fun i => every fun x => every fun y =>
    implies (both (graphValue source i x) (graphValue embedding x y)) (graphValue target i y)

def elementaryOnRank (w stage embedding : Nat) : SetFormula :=
  every fun arity => every fun count => every fun rows =>
    implies (syntaxCode w arity count rows)
      (someSet fun sat =>
        both (truthSet arity count rows stage sat)
          (eachIn count fun i => every fun source => every fun target =>
            implies (allOf [functionInto source arity stage, functionInto target arity stage,
                mappedAssignment arity embedding source target])
              (iff (graphValue sat i source) (graphValue sat i target))))

/-- There is a nonidentity elementary self-embedding at a nonzero
limit rank. Elementarity uses one uniform truth-set formula, including all internally
coded formulas in models with nonstandard natural numbers. -/
def i3Axiom : Formula :=
  (someSet fun w => someSet fun height => someSet fun stage => someSet fun embedding =>
    allOf [
      omegaSet w,
      rank height stage,
      inductiveSet height,
      functionInto embedding stage stage,
      someIn stage fun x => someIn stage fun y => both (graphValue embedding x y) (neg (eq x y)),
      elementaryOnRank w stage embedding
    ]) 0

def ZFCI3Axiom (p : Formula) : Prop := Axiom p ∨ p = choiceAxiom ∨ p = i3Axiom

def ZFCI3Provable (p : Formula) : Prop :=
  ∃ Γ : Context, (∀ q, q ∈ Γ → ZFCI3Axiom q) ∧ ND (.seq Γ p)

def ZFCI3Consistent : Prop := ¬ ZFCI3Provable .bot

def ZFCI3Model {V : Type} (E : V → V → Prop) : Prop :=
  ∀ p, ZFCI3Axiom p → ∀ s : Nat → V, eval E p s

end PalomarI3380.Logic

namespace PalomarI3380.Logic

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
def ArithTerm.bound : ArithTerm→Nat→Prop
 | .zero,_ | .one,_=>True
 | .var i,n=>i<n
 | .add p q,n | .mul p q,n=>p.bound n ∧ q.bound n
def SigmaFormula.bound : SigmaFormula→Nat→Prop
 | .atom p q _ _,n=>p.bound n ∧ q.bound n
 | .conj p q,n | .disj p q,n=>p.bound n ∧ q.bound n
 | .exists_ p,n=>p.bound (n+1)
 | .forallLt t p,n=>t.bound n ∧ p.bound (n+1)
def ArithTerm.value {V : Type} [Zero V] [One V] [Add V] [Mul V] :
    ArithTerm → (Nat → V) → V
 | .zero,_=>0 | .one,_=>1 | .var i,s=>s i
 | .add p q,s=>p.value s+q.value s
 | .mul p q,s=>p.value s*q.value s

def SigmaFormula.value {V : Type} [Zero V] [One V] [Add V] [Mul V] [LT V] :
    SigmaFormula → (Nat → V) → Prop
 | .atom p q eq pos,s=>
   let P:=if eq then p.value s=q.value s else p.value s<q.value s
   if pos then P else ¬P
 | .conj p q,s=>p.value s ∧ q.value s
 | .disj p q,s=>p.value s ∨ q.value s
 | .exists_ p,s=>∃x,p.value (pushValue s x)
 | .forallLt b p,s=>∀x,x<b.value s→p.value (pushValue s x)

abbrev ArithTerm.natValue (t : ArithTerm) (s : Nat → Nat) : Nat := t.value s
abbrev SigmaFormula.natEval (φ : SigmaFormula) (s : Nat → Nat) : Prop := φ.value s

open Internal
/-- Fully relational evaluation, including arithmetic internal to a set model. -/
def ArithTerm.graph {V:Type} (E:V→V→Prop):ArithTerm→(Nat→V)→V→Prop
 | .zero,_,z=>Numeral E 0 z
 | .one,_,z=>Numeral E 1 z
 | .var i,s,z=>NatObject E z ∧ z=s i
 | .add p q,s,z=>∃a b,p.graph E s a ∧ q.graph E s b ∧ Add E a b z
 | .mul p q,s,z=>∃a b,p.graph E s a ∧ q.graph E s b ∧ Mul E a b z
def SigmaFormula.internalEval {V:Type} (E:V→V→Prop):SigmaFormula→(Nat→V)→Prop
 | .atom p q eq pos,s=>∃a b,p.graph E s a ∧ q.graph E s b ∧
   (if pos then (if eq then a=b else E a b) else ¬(if eq then a=b else E a b))
 | .conj p q,s=>p.internalEval E s ∧ q.internalEval E s
 | .disj p q,s=>p.internalEval E s ∨ q.internalEval E s
 | .exists_ p,s=>∃x:V,NatObject E x ∧ p.internalEval E (pushValue s x)
 | .forallLt b p,s=>∃bound,b.graph E s bound ∧
   ∀x:V,NatObject E x→E x bound→p.internalEval E (pushValue s x)
/-- Correct arithmetic meaning in every ZFC + I3 model, not just well-founded or
omega-standard models. Both syntax objects are fixed finite external syntax. -/
def RepresentsArithmetic (φ:SigmaFormula) (ψ:Formula):Prop:=
 Closed ψ ∧ ∀(V:Type) (E:V→V→Prop),Nonempty V→ZFCI3Model E→
 ∀(s env:Nat→V),(∀i,NatObject E (env i))→(eval E ψ s ↔ φ.internalEval E env)
/-- Arithmetic Σ₁-soundness of ZFC + I3 under the standard interpretation in its natural numbers. -/
def ArithmeticSigma1Sound:Prop:=
 ∀φ:SigmaFormula,φ.bound 0→∀ψ:Formula,RepresentsArithmetic φ ψ→
 ZFCI3Provable ψ→∀s:Nat→Nat,φ.natEval s

end PalomarI3380.Logic

namespace I3_276

/-- All 552 actions in the supplied file. Regenerate with python3 check.py --write literal. -/
def literal : Array Nat := #[
  7, 11, 13, 18, 21, 27, 29, 35, 37, 41, 45, 51,
  54, 57, 61, 67, 70, 73, 64, 77, 57, 43, 81, 87,
  90, 92, 52, 98, 101, 59, 104, 107, 109, 113, 70, 118,
  121, 75, 125, 79, 129, 135, 139, 142, 145, 91, 149, 95,
  52, 154, 93, 103, 157, 163, 166, 169, 173, 115, 118, 52,
  177, 123, 181, 127, 185, 173, 189, 177, 193, 139, 197, 203,
  205, 147, 209, 151, 52, 214, 217, 223, 226, 209, 182, 92,
  229, 171, 41, 175, 233, 179, 169, 183, 121, 239, 242, 247,
  249, 195, 255, 209, 127, 258, 253, 207, 73, 211, 52, 262,
  218, 125, 149, 225, 89, 227, 137, 231, 265, 235, 54, 173,
  54, 242, 121, 271, 275, 251, 77, 255, 197, 279, 52, 283,
  284, 291, 70, 173, 290, 249, 293, 101, 297, 283, 118, 286,
  300, 304, 242, 311, 54, 315, 264, 302, 316, 307, 321, 181,
  325, 331, 334, 275, 161, 271, 337, 343, 345, 15, 52, 334,
  349, 355, 357, 363, 165, 367, 369, 3, 373, 379, 381, 387,
  389, 177, 392, 208, 397, 121, 401, 407, 409, 347, 413, 57,
  417, 347, 198, 229, 201, 423, 425, 431, 433, 439, 441, 447,
  449, 419, 453, 459, 146, 177, 461, 149, 365, 219, 1105, 467,
  469, 475, 477, 483, 485, 435, 488, 479, 493, 387, 141, 167,
  497, 57, 242, 503, 70, 72, 505, 511, 513, 27, 517, 519,
  521, 89, 525, 530, 533, 539, 541, 57, 462, 547, 85, 551,
  553, 239, 557, 563, 565, 571, 573, 89, 577, 583, 453, 523,
  585, 591, 593, 599, 481, 603, 70, 607, 609, 611, 465, 181,
  613, 619, 79, 322, 293, 93, 49, 19, 54, 93, 581, 89,
  436, 530, 621, 89, 625, 89, 477, 587, 629, 635, 637, 89,
  577, 519, 641, 647, 621, 259, 242, 57, 621, 651, 81, 395,
  517, 583, 653, 587, 657, 587, 621, 583, 661, 667, 669, 57,
  673, 511, 573, 583, 653, 539, 433, 679, 681, 687, 70, 691,
  509, 695, 697, 435, 701, 57, 385, 603, 705, 711, 581, 715,
  525, 719, 70, 723, 725, 731, 733, 57, 161, 739, 741, 93,
  745, 595, 749, 755, 757, 763, 70, 767, 769, 173, 70, 775,
  777, 783, 785, 791, 633, 795, 797, 57, 385, 591, 801, 807,
  64, 205, 809, 603, 813, 819, 821, 603, 825, 831, 433, 835,
  837, 603, 70, 843, 832, 846, 849, 57, 601, 839, 817, 455,
  821, 855, 533, 491, 857, 863, 633, 655, 865, 591, 601, 870,
  873, 879, 881, 887, 889, 627, 653, 826, 893, 631, 789, 603,
  433, 599, 897, 903, 905, 911, 913, 57, 917, 923, 553, 591,
  925, 455, 929, 935, 937, 531, 529, 455, 941, 947, 949, 523,
  953, 959, 957, 887, 869, 435, 70, 943, 961, 435, 965, 947,
  968, 435, 973, 778, 853, 479, 977, 687, 70, 847, 981, 475,
  985, 971, 537, 803, 989, 531, 581, 583, 637, 995, 469, 999,
  1001, 803, 957, 1007, 1009, 57, 1013, 563, 1017, 1023, 553, 1027,
  1029, 627, 209, 559, 1033, 639, 1037, 754, 937, 603, 70, 783,
  1041, 1047, 1049, 475, 1053, 803, 1057, 603, 613, 1063, 1065, 939,
  1021, 639, 517, 651, 1069, 863, 1073, 935, 1077, 867, 1081, 867,
  1085, 579, 1089, 1095, 1097, 1103, 593, 447, 945, 487, 445, 587
]

def packedLiteral : Nat := 0x4966f4f3bb137e94627c4988f10521c3d6c70e5b1c3574f0c5afc2d5168153fbfd7570a613a654b708591c1d3b70660bc1161e1192dba95e50353fc0945e34539c058068a5ffbf9466fd41cbf17deef591be97ce755f1a7d48e91509bdd646865e5bd93b6f55a784655ef44efb55614f34d9bc8766f14d9bc175e118d9b656eeef5dfbb9416ed5d9bad38e84509ba974ee84e3b9d49e8a5cdb95072e45c7b8970ee052b9b14b6c553bb7d674a3539b796eedc5b7b696cc96527b6151e9e5afb593d6855abb3538ecc5a3a59072d45a73406961192db456866c59fb394b6cd599b2d4b6ca46684064ec8527981072c758da7962ec4587b0960e11856b015fe1197daf55e6bb529ae90bab95718a1072b756dad55a611967a0d59691563ac14b66041cabd366ae55b9fd56611957aa954e6c50da8d48e8f4ffaa1072a754da9548e9b525a91496a3523a0531614545a6d0723c881a6d50ea0503a410b29f53da754967742ca710b29b5091b40b29142e8360260c42e92528413d35a6516a74531a614be1192d9e14ae94527a4941671523a410b28f51da354668b477a2944e155119ce0728750da154248342ca0940e8140da013fe7e4240463ee3c81c9f114e234c19ed3be7a0d99e53c6774ed9d53a71446d96d12a73458892396714d19c137e6e4db9b135e6a4d38c91ca318ad9a1072674ad99932e6443c98d1a0620589853065f4bd9750065c4b78a52d6594b195d29c0d0079592ae544878a1226538a594516a5049993c25c4209d83626e3c89812c23c1d88d9290ca4947c92215a1189191c2360d08b8c51fe1347d91321e1e47903615a0d8759091ce224718591c22543e8da20c0d06984919e3f48107f1a23fc618f91ee3c87787916e2a4598e915e0a4558e50b82d8688e21be3646b03412e344498cd196314458c11622f4568b90fe2d43d8b10681d8398ad1522985189d0ce1744d0340be2542d89111c22c4388109e1f4258790ec1183886d0d61a01d8650c40d02e05a0ae1441583909a100248460860f41c8360660b4148250460740d81502403405807

def machine : PalomarI3380.Machine := ⟨276, packedLiteral⟩

end I3_276

namespace I3_276

namespace Theory

open PalomarI3380.Logic

abbrev ZFAxiom := PalomarI3380.Logic.Axiom
abbrev choiceAxiom := PalomarI3380.Logic.choiceAxiom
abbrev i3Axiom := PalomarI3380.Logic.i3Axiom

/-- The axioms of ZF together with Choice and I3. -/
abbrev Axiom := ZFCI3Axiom
abbrev Provable := ZFCI3Provable
abbrev Consistent := ZFCI3Consistent
abbrev Model {V : Type} (E : V → V → Prop) := ZFCI3Model E
abbrev ArithmeticSigma1Sound := PalomarI3380.Logic.ArithmeticSigma1Sound

end Theory

open PalomarI3380 (HaltsFrom blank)
open PalomarI3380.Logic

namespace Internal

open PalomarI3380.Logic.Internal

variable {V : Type} (E : V → V → Prop)

def LiteralStep (s t : Configuration V) : Prop :=
  ∃ q : Fin 276, Numeral E q.val s.state ∧ ∃ read : Bool,
    let row := literal[2 * q.val + (if read then 1 else 0)]?.getD 0
    Move E read (row / 2 % 2 == 1) (row % 2 == 1) (row / 4) s t

/-- An internal finite history of the exact 276-state machine. Its length
and entries may be nonstandard in a model of ZFC + I3. -/
def Halts : Prop :=
  ∃ n domain history zero start finish,
    NatObject E n ∧ Succ E n domain ∧ FunctionOn E history domain ∧ Empty E zero ∧
      ConfigurationCode E ⟨zero, zero, zero⟩ start ∧ At E history zero start ∧
      At E history n finish ∧
      (∃ final, ConfigurationCode E final finish ∧ Numeral E 276 final.state) ∧
      ∀ i, E i n → ∃ next s t before after, Succ E i next ∧
        At E history i before ∧ At E history next after ∧
        ConfigurationCode E s before ∧ ConfigurationCode E t after ∧ LiteralStep E s t

end Internal

/-- A closed set-theoretic sentence for halting of the 276-state machine. -/
def RepresentsHalting (H : Formula) : Prop :=
  Closed H ∧ ∀ (V : Type) (E : V → V → Prop), Nonempty V → Theory.Model E →
    ∀ env : Nat → V, eval E H env ↔ Internal.Halts E

/-- Conditional independence for the literal 276-state machine on a blank tape. -/
def ExactClaim : Prop :=
  ∃ H : Formula, RepresentsHalting H ∧
    (Theory.Consistent → ¬ HaltsFrom machine blank ∧ ¬ Theory.Provable (Neg H)) ∧
    (Theory.ArithmeticSigma1Sound → ¬ Theory.Provable H ∧ ¬ Theory.Provable (Neg H))

/-- The conditional independence proposition for the literal I3-276 machine. -/
abbrev IndependenceChallenge : Prop := ExactClaim

end I3_276

namespace I3_276

open PalomarI3380 (HaltsFrom blank)
open PalomarI3380.Logic

theorem nonhalting_iff_consistency : (¬ HaltsFrom machine blank) ↔ Theory.Consistent := by
  sorry

theorem exactClaim : IndependenceChallenge := by
  sorry

end I3_276
