module
public meta import Lean.Elab.Command

@[expose] public section

/-! Symbolic decoding of the recovered Extra macros. Numeric literals on the
stack are distinguished from constructed formulas. Code 1 in formula position
denotes v₀ ∈ v₀. The parser checks the operand types and final stack shape. -/
namespace I0_387.Source

inductive Named where
  | truth
  | imp (p q : Named)
  | mem (x y : Nat)
  | all (x : Nat) (p : Named)
  | eq (x y : Nat)
  deriving DecidableEq, Inhabited

inductive Item where
  | lit (x : Nat)
  | form (p : Named)
  deriving DecidableEq, Inhabited

def Item.formula : Item → Option Named
  | .form p => some p
  | .lit 0 => some .truth
  | .lit 1 => some (.mem 0 0)
  | _ => none

def combine (c : Char) (l r : Item) : Option Named := do
  match c, l, r with
  | 'm', .lit x, .lit y => return .mem x y
  | 'e', .lit x, .lit y => return .eq x y
  | 'u', .lit x, t => return .all x (← t.formula)
  | 'i', a, b => return .imp (← a.formula) (← b.formula)
  | _, _, _ => none

structure State where
  a : Nat := 0
  b : Nat := 0
  c : Nat := 0
  stack : List Item := []

def read (s : State) (op : Char) : Option State := do
  match op with
  | 'A' => return {s with a := s.a + 1}
  | 'B' => return {s with b := s.b + 1}
  | 'C' => return {s with c := s.c + 1}
  | 'X' => return {s with a := 0}
  | 'Y' => return {s with b := 0}
  | 'Z' => return {s with c := 0}
  | 'a' => return {s with stack := .lit s.a :: s.stack}
  | 'b' => return {s with stack := .lit s.b :: s.stack}
  | 'c' => return {s with stack := .lit s.c :: s.stack}
  | c =>
    if c.isDigit then return {s with stack := .lit (c.toNat - '0'.toNat) :: s.stack}
    let r :: l :: rest := s.stack | none
    return {s with stack := .form (← combine c l r) :: rest}

/-- Both formula constructors must remain on the stack and all three
dynamic label counters must have returned to zero. Choice is emitted first. -/
def decode (word : List Char) : Option (Named × Named) := do
  let s ← word.foldlM read {}
  match s with
  | ⟨0,0,0,[.form rank, .form choice]⟩ => return (choice, rank)
  | _ => none

/-- Expand the ASCII word to a character list at elaboration time, so
kernel reduction never traverses UTF-8 decoding proofs. -/
macro "chars! " w:str : term => do
  let cs : Array (Lean.TSyntax `term) := w.getString.toList.toArray.map fun c => Lean.quote c
  `([$[$cs],*])

def word392 : List Char :=
  chars! "AACbccaabmcambbcmbamiu1iiiucbm1iiucbma44am4bmcbbam4bmcbm1iiiucam1iiu1ii1iiucam1iiu1iiiuucb4abcbmccbm44cmaabmbb4mbamiccbmcamiubcmi1ii1iu1iiu1iiuiu1iiu1i664maa6mbbcm33cm44cm66cm44amb4mbb4m3bmbcmiiuiiu1i36mb4mib4m36mi1iibbam4bmaabm6amacmiiuiiuiiiuiuiuiuiu1iiu1i664maa4mccbmcamiubbam33cmaa6mccbmcamiubbcm44amb4mbb4m3bmbcmiiuiiuiu1ibbcm44am34maa4mbamacmiiuiiuiuiiiu1iiuiu1iiiu1iiucbmbbcm33cm44amb4mbb4m3bmbcmiiuiiuiu1iiu44bmcaabmbb4mbamiucam1iiiucam1iiuiubbcm44amb4maa4mbamacmiiuiiu44cmaa4m44am4bmiuiuiu1iiiuiiiiiiuuuu1iXZ"

def word387 : List Char :=
  chars! "AACbccaabmcambbcmbamiu1iiiucbm1iiucbma44am4bmcbbam4bmcbm1iiiucam1iiu1ii1iiucam1iiu1iiiuucb4abcbmccbm44cmaabmbb4mbamiccbmcamiubcmi1ii1iu1iiu1iiuiu1iiu1i664maa6mbbcm33cm44cm66cm44amb4mbb4m3bmbcmiiuiiu1i36mb4mib4m36mi1iibbam4bmaabm6amacmiiuiiuiiiuiuiuiuiu1iiu1i664maa4mccbmcamiubbam33cmaa6mccbmcamiubbcm44amb4mbb4m3bmbcmiiuiiuiu1ibbcm44am34maa4mbamacmiiuiiuiuiiiu1iiuiu1iiiu1iiuabebbcm33cm44amb4mbb4m3bmbcmiiuiiuiu1iiu44amcbbam4bmcbm1iiiucam1iiuiubbcm44amb4maa4mbamacmiiuiiu44cmaa4m44am4bmiuiuiu1iiiuiiiiiiuuuu1iXZ"

def slice (w : List Char) (l r : Nat) := (w.drop l).take (r-l)

set_option maxRecDepth 12000 in
theorem edit_exact :
    let w := word392
    word387 = (w.take 375 ++ (chars! "abe") ++ slice w 378 415 ++
      (chars! "44am") ++ slice w 45 68 ++ (chars! "iu") ++ w.drop 450) := by rfl

abbrev falsum : Named := .mem 0 0
def neg (p : Named) : Named := .imp p falsum

structure Clauses where
  stage : Named
  atomic : Named
  predecessor : Named
  initial : Named
  total : Named
  extend : Named
  noMove : Named
  deriving Inhabited, DecidableEq

def Clauses.rank (c : Clauses) : Named :=
  neg (.all 1 (.all 0 (.all 4 (.all 2
    (.imp c.stage (.imp c.atomic (.imp c.predecessor (.imp c.initial
      (.imp c.total (.imp c.extend c.noMove))))))))))

def allIn (x set : Nat) (p : Named) : Named := .all x (.imp (.mem x set) p)
def sub (a b i : Nat) : Named := allIn i a (.mem i b)
def noEdge (d g x y t u : Nat) : Named :=
  allIn t g (.imp (.mem x t) (allIn u t (.imp (.mem y u) (.mem u d))))

def choice : Named :=
  (.all 0 (.all 1 (.imp (.all 1 (.imp (allIn 2 0 (.imp (.mem 1 2) (neg (sub 1 2 0)))) (neg (.mem 1
    0)))) (.imp (.mem 1 0) (neg (.all 2 (.imp (allIn 4 2 (neg (.imp (.mem 4 0) (neg (.all 1 (.imp
    (allIn 0 2 (.imp (.mem 4 0) (neg (.mem 1 0)))) (neg (.mem 1 2)))))))) (neg (.mem 1 2)))))))))

def original : Clauses where
  stage :=
    (neg (.all 0 (.imp (.mem 1 0) (neg (allIn 1 0 (allIn 4 1 (neg (allIn 2 0 (neg (.all 0 (neg (.imp
    (.imp (.mem 0 4) (.mem 0 2)) (neg (.imp (sub 0 2 1) (.mem 0 1)))))))))))))))
  atomic :=
    (neg (allIn 6 4 (neg (allIn 2 6 (allIn 0 1 (allIn 3 1 (allIn 4 1 (allIn 6 1 (.imp (neg (noEdge 1
    2 0 3 4 0)) (.imp (.imp (.imp (.mem 3 6) (.mem 0 4)) (neg (.imp (.mem 0 4) (.mem 3 6)))) (noEdge
    1 2 4 6 0 2)))))))))))
  predecessor :=
    (allIn 6 4 (neg (allIn 2 4 (.imp (sub 0 2 1) (neg (allIn 0 2 (allIn 3 1 (neg (allIn 2 6 (.imp
    (sub 0 2 1) (.imp (neg (allIn 0 1 (noEdge 1 2 0 3 4 0))) (allIn 0 1 (noEdge 1 2 3 0 4
    2)))))))))))))
  initial :=
    (.mem 1 0)
  total :=
    (allIn 0 1 (neg (allIn 3 1 (noEdge 1 2 0 3 4 0))))
  extend :=
    (allIn 4 0 (.all 1 (.imp (allIn 2 0 (.imp (sub 4 2 0) (neg (.mem 1 2)))) (neg (.mem 1 2)))))
  noMove :=
    (allIn 0 1 (.imp (noEdge 1 2 0 0 4 2) (neg (allIn 4 1 (allIn 2 4 (sub 2 0 4))))))

/-- The bound variables are 4 = p, 1 = q, 0 = H. The ambient J is 2.
Writing the negative test explicitly records its exact scope in the word. -/
def directed : Named :=
  .all 4 (.imp (.mem 4 2) (.all 1
    (.imp (.all 0 (.imp (.mem 0 2) (.imp (.mem 4 0) (neg (.mem 1 0)))))
      (neg (.mem 1 2)))))

def revised : Clauses := {original with initial := .eq 2 0, extend := directed}

set_option maxRecDepth 12000 in
theorem decoded_392 : decode word392 = some (choice, original.rank) := by rfl
set_option maxRecDepth 12000 in
theorem decoded_387 : decode word387 = some (choice, revised.rank) := by rfl

def put {U : Type} (v : Nat → U) (key : Nat) (x : U) (i : Nat) : U :=
  if i = key then x else v i

def Named.eval {U : Type} (E : U → U → Prop) (v : Nat → U) : Named → Prop
  | .truth => True
  | .mem x y => E (v x) (v y)
  | .eq x y => v x = v y
  | .imp p q => p.eval E v → q.eval E v
  | .all i p => ∀ x, p.eval E (put v i x)

theorem directed_iff {U} (E : U → U → Prop) (irr : ∀ x, ¬E x x) (v : Nat → U) :
    directed.eval E v ↔ ∀ p, E p (v 2) → ∀ q, E q (v 2) → ∃ h, E h (v 2) ∧ E p h ∧ E q h := by
  classical
  simp only [directed, neg, Named.eval, put, Nat.reduceEqDiff, ↓reduceIte, irr]
  grind

end I0_387.Source
