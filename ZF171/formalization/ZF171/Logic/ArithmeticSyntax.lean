module

public import Turing.SetTheory.Membership.PairFormulas

open Turing.Logic.Membership

@[expose] public section

namespace ZF171.Logic

open Turing.SetTheory.Arithmetic ScopedFormula

def emptyF {n : Nat} (a : Fin n) : ScopedFormula n :=
  all (neg (memAt (0 : Fin _) a.succ))

@[simp] theorem holds_emptyF (a : Fin n) :
    Turing.Logic.Membership.eval E (emptyF a).formula s ↔ Empty E (s a) := by
  simp [emptyF, Turing.SetTheory.Arithmetic.Empty, pushValue]

def succF {n : Nat} (a b : Fin n) : ScopedFormula n :=
  all (iff (memAt (0 : Fin _) b.succ) (either (memAt (0 : Fin _) a.succ) (eqAt (0 : Fin _) a.succ)))

@[simp] theorem holds_succF (a b : Fin n) :
    Turing.Logic.Membership.eval E (succF a b).formula s ↔ Succ E (s a) (s b) := by
  simp [succF, Succ, pushValue]

def atF {n : Nat} (f x y : Fin n) : ScopedFormula n :=
  ex (both (memAt (0 : Fin _) f.succ) (orderedPair x.succ y.succ (0 : Fin _)))

@[simp] theorem holds_atF (f x y : Fin n) :
    Turing.Logic.Membership.eval E (atF f x y).formula s ↔ At E (s f) (s x) (s y) := by
  simp [atF, At, pushValue]

def funF {n : Nat} (f domain : Fin n) : ScopedFormula n :=
  both (all (implies (memAt (0 : Fin _) domain.succ) (ex (both (atF f.succ.succ (0 : Fin _).succ (0 : Fin _)) (all (implies (atF f.succ.succ.succ (0 : Fin _).succ.succ (0 : Fin _)) (eqAt (0 : Fin _) (0 : Fin _).succ))))))) (all (implies (memAt (0 : Fin _) f.succ) (ex (ex (both (memAt (0 : Fin _).succ domain.succ.succ.succ) (orderedPair (0 : Fin _).succ (0 : Fin _) (0 : Fin _).succ.succ))))))

@[simp] theorem holds_funF (f domain : Fin n) :
    Turing.Logic.Membership.eval E (funF f domain).formula s ↔ FunctionOn E (s f) (s domain) := by
  simp [funF, FunctionOn, pushValue]

def indF {n : Nat} (a : Fin n) : ScopedFormula n :=
  both (ex (both (emptyF (0 : Fin _)) (memAt (0 : Fin _) a.succ))) (all (implies (memAt (0 : Fin _) a.succ) (ex (both (succF (0 : Fin _).succ (0 : Fin _)) (memAt (0 : Fin _) a.succ.succ)))))

@[simp] theorem holds_indF (a : Fin n) :
    Turing.Logic.Membership.eval E (indF a).formula s ↔ Inductive E (s a) := by
  simp [indF, Inductive, pushValue]

def omegaF {n : Nat} (w : Fin n) : ScopedFormula n :=
  both (indF w) (all (implies (indF (0 : Fin _)) (all (implies (memAt (0 : Fin _) w.succ.succ) (memAt (0 : Fin _) (0 : Fin _).succ)))))

@[simp] theorem holds_omegaF (w : Fin n) :
    Turing.Logic.Membership.eval E (omegaF w).formula s ↔ Omega E (s w) := by
  simp [omegaF, Omega, pushValue]

def natF {n : Nat} (a : Fin n) : ScopedFormula n :=
  ex (both (omegaF (0 : Fin _)) (memAt a.succ (0 : Fin _)))

@[simp] theorem holds_natF (a : Fin n) :
    Turing.Logic.Membership.eval E (natF a).formula s ↔ NatObject E (s a) := by
  simp [natF, NatObject, pushValue]

def numeralF : (k : Nat) → {n : Nat} → Fin n → ScopedFormula n
  | 0, _, a => emptyF a
  | k+1, _, a => ex (both (numeralF k 0) (succF 0 a.succ))

@[simp] theorem holds_numeralF (k : Nat) {n : Nat} (a : Fin n) :
    Turing.Logic.Membership.eval E (numeralF k a).formula s ↔ Numeral E k (s a) := by
  induction k generalizing n s with
  | zero => simp [numeralF, Numeral]
  | succ k ih => simp [numeralF, Numeral, ih, pushValue]

def addF {n : Nat} (a b c : Fin n) : ScopedFormula n :=
  both (natF a) (both (natF b) (both (natF c) (ex (ex (ex (both (emptyF (0 : Fin _).succ.succ) (both (succF b.succ.succ.succ (0 : Fin _).succ) (both (funF (0 : Fin _) (0 : Fin _).succ) (both (atF (0 : Fin _) (0 : Fin _).succ.succ a.succ.succ.succ) (both (atF (0 : Fin _) b.succ.succ.succ c.succ.succ.succ) (both (all (all (implies (memAt (0 : Fin _).succ (0 : Fin _).succ.succ.succ) (implies (atF (0 : Fin _).succ.succ (0 : Fin _).succ (0 : Fin _)) (natF (0 : Fin _)))))) (all (implies (memAt (0 : Fin _) b.succ.succ.succ.succ) (ex (ex (ex (both (succF (0 : Fin _).succ.succ.succ (0 : Fin _).succ.succ) (both (atF (0 : Fin _).succ.succ.succ.succ (0 : Fin _).succ.succ.succ (0 : Fin _).succ) (both (atF (0 : Fin _).succ.succ.succ.succ (0 : Fin _).succ.succ (0 : Fin _)) (succF (0 : Fin _).succ (0 : Fin _)))))))))))))))))))))

@[simp] theorem holds_addF (a b c : Fin n) :
    Turing.Logic.Membership.eval E (addF a b c).formula s ↔ Add E (s a) (s b) (s c) := by
  simp [addF, Turing.SetTheory.Arithmetic.Add, pushValue]

def mulF {n : Nat} (a b c : Fin n) : ScopedFormula n :=
  both (natF a) (both (natF b) (both (natF c) (ex (ex (ex (both (emptyF (0 : Fin _).succ.succ) (both (succF b.succ.succ.succ (0 : Fin _).succ) (both (funF (0 : Fin _) (0 : Fin _).succ) (both (atF (0 : Fin _) (0 : Fin _).succ.succ (0 : Fin _).succ.succ) (both (atF (0 : Fin _) b.succ.succ.succ c.succ.succ.succ) (both (all (all (implies (memAt (0 : Fin _).succ (0 : Fin _).succ.succ.succ) (implies (atF (0 : Fin _).succ.succ (0 : Fin _).succ (0 : Fin _)) (natF (0 : Fin _)))))) (all (implies (memAt (0 : Fin _) b.succ.succ.succ.succ) (ex (ex (ex (both (succF (0 : Fin _).succ.succ.succ (0 : Fin _).succ.succ) (both (atF (0 : Fin _).succ.succ.succ.succ (0 : Fin _).succ.succ.succ (0 : Fin _).succ) (both (atF (0 : Fin _).succ.succ.succ.succ (0 : Fin _).succ.succ (0 : Fin _)) (addF (0 : Fin _).succ a.succ.succ.succ.succ.succ.succ.succ (0 : Fin _)))))))))))))))))))))

@[simp] theorem holds_mulF (a b c : Fin n) :
    Turing.Logic.Membership.eval E (mulF a b c).formula s ↔ Mul E (s a) (s b) (s c) := by
  simp [mulF, Turing.SetTheory.Arithmetic.Mul, pushValue]

def bitF (bit : Bool) {n : Nat} (x y : Fin n) : ScopedFormula n :=
  ex (ex (ex (both (numeralF (if bit then 1 else 0) (0 : Fin _).succ.succ)
    (both (numeralF 2 (0 : Fin _).succ)
    (both (mulF (0 : Fin _).succ x.succ.succ.succ 0)
          (addF (0 : Fin _).succ.succ 0 y.succ.succ.succ))))))

@[simp] theorem holds_bitF (b : Bool) (x y : Fin n) :
    Turing.Logic.Membership.eval E (bitF b x y).formula s ↔ BitCons E b (s x) (s y) := by
  simp [bitF, BitCons, pushValue]

end ZF171.Logic
