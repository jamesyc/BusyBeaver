module

public import Turing.Theory.ZF.MembershipSyntax

open Turing.Logic.Membership

@[expose] public section

namespace ZF171.Logic

open Turing.Theory.ZF
open Turing.SetTheory.Arithmetic Scoped

def emptyF {n : Nat} (a : Fin n) : Scoped n :=
  all (neg (mem (0 : Fin _) a.succ))

@[simp] theorem holds_emptyF (a : Fin n) :
    Holds E s (emptyF a) ↔ Empty E (s a) := by
  simp [emptyF, Turing.SetTheory.Arithmetic.Empty, pushValue]

def succF {n : Nat} (a b : Fin n) : Scoped n :=
  all (iff_ (mem (0 : Fin _) b.succ) (disj (mem (0 : Fin _) a.succ) (eq (0 : Fin _) a.succ)))

@[simp] theorem holds_succF (a b : Fin n) :
    Holds E s (succF a b) ↔ Succ E (s a) (s b) := by
  simp [succF, Succ, pushValue]

def atF {n : Nat} (f x y : Fin n) : Scoped n :=
  ex (conj (mem (0 : Fin _) f.succ) (ordPairF x.succ y.succ (0 : Fin _)))

@[simp] theorem holds_atF (f x y : Fin n) :
    Holds E s (atF f x y) ↔ At E (s f) (s x) (s y) := by
  simp [atF, At, pushValue]

def funF {n : Nat} (f domain : Fin n) : Scoped n :=
  conj (all (impl (mem (0 : Fin _) domain.succ) (ex (conj (atF f.succ.succ (0 : Fin _).succ (0 : Fin _)) (all (impl (atF f.succ.succ.succ (0 : Fin _).succ.succ (0 : Fin _)) (eq (0 : Fin _) (0 : Fin _).succ))))))) (all (impl (mem (0 : Fin _) f.succ) (ex (ex (conj (mem (0 : Fin _).succ domain.succ.succ.succ) (ordPairF (0 : Fin _).succ (0 : Fin _) (0 : Fin _).succ.succ))))))

@[simp] theorem holds_funF (f domain : Fin n) :
    Holds E s (funF f domain) ↔ FunctionOn E (s f) (s domain) := by
  simp [funF, FunctionOn, pushValue]

def indF {n : Nat} (a : Fin n) : Scoped n :=
  conj (ex (conj (emptyF (0 : Fin _)) (mem (0 : Fin _) a.succ))) (all (impl (mem (0 : Fin _) a.succ) (ex (conj (succF (0 : Fin _).succ (0 : Fin _)) (mem (0 : Fin _) a.succ.succ)))))

@[simp] theorem holds_indF (a : Fin n) :
    Holds E s (indF a) ↔ Inductive E (s a) := by
  simp [indF, Inductive, pushValue]

def omegaF {n : Nat} (w : Fin n) : Scoped n :=
  conj (indF w) (all (impl (indF (0 : Fin _)) (all (impl (mem (0 : Fin _) w.succ.succ) (mem (0 : Fin _) (0 : Fin _).succ)))))

@[simp] theorem holds_omegaF (w : Fin n) :
    Holds E s (omegaF w) ↔ Omega E (s w) := by
  simp [omegaF, Omega, pushValue]

def natF {n : Nat} (a : Fin n) : Scoped n :=
  ex (conj (omegaF (0 : Fin _)) (mem a.succ (0 : Fin _)))

@[simp] theorem holds_natF (a : Fin n) :
    Holds E s (natF a) ↔ NatObject E (s a) := by
  simp [natF, NatObject, pushValue]

def numeralF : (k : Nat) → {n : Nat} → Fin n → Scoped n
  | 0, _, a => emptyF a
  | k+1, _, a => ex (conj (numeralF k 0) (succF 0 a.succ))

@[simp] theorem holds_numeralF (k : Nat) {n : Nat} (a : Fin n) :
    Holds E s (numeralF k a) ↔ Numeral E k (s a) := by
  induction k generalizing n s with
  | zero => simp [numeralF, Numeral]
  | succ k ih => simp [numeralF, Numeral, ih, pushValue]

def addF {n : Nat} (a b c : Fin n) : Scoped n :=
  conj (natF a) (conj (natF b) (conj (natF c) (ex (ex (ex (conj (emptyF (0 : Fin _).succ.succ) (conj (succF b.succ.succ.succ (0 : Fin _).succ) (conj (funF (0 : Fin _) (0 : Fin _).succ) (conj (atF (0 : Fin _) (0 : Fin _).succ.succ a.succ.succ.succ) (conj (atF (0 : Fin _) b.succ.succ.succ c.succ.succ.succ) (conj (all (all (impl (mem (0 : Fin _).succ (0 : Fin _).succ.succ.succ) (impl (atF (0 : Fin _).succ.succ (0 : Fin _).succ (0 : Fin _)) (natF (0 : Fin _)))))) (all (impl (mem (0 : Fin _) b.succ.succ.succ.succ) (ex (ex (ex (conj (succF (0 : Fin _).succ.succ.succ (0 : Fin _).succ.succ) (conj (atF (0 : Fin _).succ.succ.succ.succ (0 : Fin _).succ.succ.succ (0 : Fin _).succ) (conj (atF (0 : Fin _).succ.succ.succ.succ (0 : Fin _).succ.succ (0 : Fin _)) (succF (0 : Fin _).succ (0 : Fin _)))))))))))))))))))))

@[simp] theorem holds_addF (a b c : Fin n) :
    Holds E s (addF a b c) ↔ Add E (s a) (s b) (s c) := by
  simp [addF, Turing.SetTheory.Arithmetic.Add, pushValue]

def mulF {n : Nat} (a b c : Fin n) : Scoped n :=
  conj (natF a) (conj (natF b) (conj (natF c) (ex (ex (ex (conj (emptyF (0 : Fin _).succ.succ) (conj (succF b.succ.succ.succ (0 : Fin _).succ) (conj (funF (0 : Fin _) (0 : Fin _).succ) (conj (atF (0 : Fin _) (0 : Fin _).succ.succ (0 : Fin _).succ.succ) (conj (atF (0 : Fin _) b.succ.succ.succ c.succ.succ.succ) (conj (all (all (impl (mem (0 : Fin _).succ (0 : Fin _).succ.succ.succ) (impl (atF (0 : Fin _).succ.succ (0 : Fin _).succ (0 : Fin _)) (natF (0 : Fin _)))))) (all (impl (mem (0 : Fin _) b.succ.succ.succ.succ) (ex (ex (ex (conj (succF (0 : Fin _).succ.succ.succ (0 : Fin _).succ.succ) (conj (atF (0 : Fin _).succ.succ.succ.succ (0 : Fin _).succ.succ.succ (0 : Fin _).succ) (conj (atF (0 : Fin _).succ.succ.succ.succ (0 : Fin _).succ.succ (0 : Fin _)) (addF (0 : Fin _).succ a.succ.succ.succ.succ.succ.succ.succ (0 : Fin _)))))))))))))))))))))

@[simp] theorem holds_mulF (a b c : Fin n) :
    Holds E s (mulF a b c) ↔ Mul E (s a) (s b) (s c) := by
  simp [mulF, Turing.SetTheory.Arithmetic.Mul, pushValue]

def bitF (bit : Bool) {n : Nat} (x y : Fin n) : Scoped n :=
  ex (ex (ex (conj (numeralF (if bit then 1 else 0) (0 : Fin _).succ.succ)
    (conj (numeralF 2 (0 : Fin _).succ)
    (conj (mulF (0 : Fin _).succ x.succ.succ.succ 0)
          (addF (0 : Fin _).succ.succ 0 y.succ.succ.succ))))))

@[simp] theorem holds_bitF (b : Bool) (x y : Fin n) :
    Holds E s (bitF b x y) ↔ BitCons E b (s x) (s y) := by
  simp [bitF, BitCons, pushValue]

end ZF171.Logic
