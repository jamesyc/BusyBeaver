module

public import Turing.Theory.ZF.Basic

open Turing.Logic.Membership

/-! Compositional construction of closed formulas. The bound carried by each
node prevents free-variable capture when the halting sentence is assembled. -/

@[expose] public section

namespace Turing.Theory.ZF

structure Scoped (n : Nat) where
  body : Formula
  bound_ok : Bound body n

namespace Scoped

def mem (i j : Fin n) : Scoped n := ⟨.mem i j, i.isLt, j.isLt⟩
def eq (i j : Fin n) : Scoped n := ⟨.eq i j, i.isLt, j.isLt⟩
def bot : Scoped n := ⟨.bot, True.intro⟩
def conj (p q : Scoped n) : Scoped n := ⟨.and p.body q.body, p.bound_ok, q.bound_ok⟩
def disj (p q : Scoped n) : Scoped n := ⟨.or p.body q.body, p.bound_ok, q.bound_ok⟩
def impl (p q : Scoped n) : Scoped n := ⟨.imp p.body q.body, p.bound_ok, q.bound_ok⟩
def neg (p : Scoped n) : Scoped n := impl p bot
def iff_ (p q : Scoped n) : Scoped n := conj (impl p q) (impl q p)
def all (p : Scoped (n + 1)) : Scoped n := ⟨.all p.body, p.bound_ok⟩
def ex (p : Scoped (n + 1)) : Scoped n := ⟨.ex p.body, p.bound_ok⟩

def Holds (E : V → V → Prop) (s : Nat → V) (p : Scoped n) : Prop := eval E p.body s

@[simp] theorem holds_mem (i j : Fin n) : Holds E s (mem i j) ↔ E (s i) (s j) := Iff.rfl
@[simp] theorem holds_eq (i j : Fin n) : Holds E s (eq i j) ↔ s i = s j := Iff.rfl
@[simp] theorem holds_bot : Holds E s (bot : Scoped n) ↔ False := Iff.rfl
@[simp] theorem holds_conj (p q : Scoped n) : Holds E s (conj p q) ↔ Holds E s p ∧ Holds E s q := Iff.rfl
@[simp] theorem holds_disj (p q : Scoped n) : Holds E s (disj p q) ↔ Holds E s p ∨ Holds E s q := Iff.rfl
@[simp] theorem holds_impl (p q : Scoped n) : Holds E s (impl p q) ↔ (Holds E s p → Holds E s q) := Iff.rfl
@[simp] theorem holds_neg (p : Scoped n) : Holds E s (neg p) ↔ ¬ Holds E s p := Iff.rfl
@[simp] theorem holds_iff (p q : Scoped n) : Holds E s (iff_ p q) ↔ (Holds E s p ↔ Holds E s q) :=
  ⟨fun ⟨h, k⟩ => ⟨h, k⟩, fun h => ⟨h.mp, h.mpr⟩⟩
@[simp] theorem holds_all (p : Scoped (n+1)) : Holds E s (all p) ↔ ∀ x, Holds E (pushValue s x) p := Iff.rfl
@[simp] theorem holds_ex (p : Scoped (n+1)) : Holds E s (ex p) ↔ ∃ x, Holds E (pushValue s x) p := Iff.rfl

def anyOf (xs : List α) (f : α → Scoped n) : Scoped n :=
  xs.foldr (fun a p => disj (f a) p) bot

@[simp] theorem holds_anyOf (xs : List α) (f : α → Scoped n) :
    Holds E s (anyOf xs f) ↔ ∃ a ∈ xs, Holds E s (f a) := by
  induction xs with
  | nil => simp [anyOf]
  | cons x xs ih =>
    change Holds E s (disj (f x) (anyOf xs f)) ↔ _
    simp [ih]
end Scoped
open Turing.SetTheory.Arithmetic Scoped

def pairF {n : Nat} (a b p : Fin n) : Scoped n :=
  all (iff_ (mem (0 : Fin _) p.succ) (disj (eq (0 : Fin _) a.succ) (eq (0 : Fin _) b.succ)))

@[simp] theorem holds_pairF (a b p : Fin n) :
    Holds E s (pairF a b p) ↔ Pair E (s a) (s b) (s p) := by
  simp [pairF, Pair, pushValue]

def ordPairF {n : Nat} (a b p : Fin n) : Scoped n :=
  ex (ex (conj (pairF a.succ.succ a.succ.succ (0 : Fin _).succ) (conj (pairF a.succ.succ b.succ.succ (0 : Fin _)) (pairF (0 : Fin _).succ (0 : Fin _) p.succ.succ))))

@[simp] theorem holds_ordPairF (a b p : Fin n) :
    Holds E s (ordPairF a b p) ↔ OrderedPair E (s a) (s b) (s p) := by
  simp [ordPairF, OrderedPair, pushValue]

end Turing.Theory.ZF
