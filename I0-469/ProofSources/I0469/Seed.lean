module
public import Std

@[expose] public section
namespace PalomarI0469.Seed

/-! Execution of the seed routine at the nine normalized source sites in
`data/phase-proof.json`. The two scratch choices correspond to the original
and rehomed S32 routines. The other five live registers are carried unchanged. -/

structure Registers where
  nextProof : Nat
  proofList : Nat
  scratch1 : Nat
  scratch2 : Nat
  other : Fin 5 → Nat

def scratch (lane : Bool) (r : Registers) : Nat :=
  if lane then r.scratch2 else r.scratch1

def setScratch (lane : Bool) (value : Nat) (r : Registers) : Registers :=
  if lane then { r with scratch2 := value } else { r with scratch1 := value }

inductive PC where
  | fresh | debitDone | testNext | creditList | creditScratch | copyBack
  | creditNext | testScratch | restoreBack | reader
  deriving DecidableEq

/-- Break and continue have the destinations obtained by normalizing the
binary instruction-pointer word. `reader` is the boundary of this routine. -/
def step (lane : Bool) : PC × Registers → PC × Registers
  | (.fresh, r) =>
      if r.proofList = 0 then (.testNext, r)
      else (.debitDone, { r with proofList := r.proofList - 1 })
  | (.debitDone, r) => (.reader, r)
  | (.testNext, r) =>
      if r.nextProof = 0 then (.creditNext, r)
      else (.creditList, { r with nextProof := r.nextProof - 1 })
  | (.creditList, r) => (.creditScratch, { r with proofList := r.proofList + 1 })
  | (.creditScratch, r) => (.copyBack, setScratch lane (scratch lane r + 1) r)
  | (.copyBack, r) => (.testNext, r)
  | (.creditNext, r) => (.testScratch, { r with nextProof := r.nextProof + 1 })
  | (.testScratch, r) =>
      if scratch lane r = 0 then (.reader, r)
      else (.restoreBack, setScratch lane (scratch lane r - 1) r)
  | (.restoreBack, r) => (.creditNext, r)
  | (.reader, r) => (.reader, r)

def run (lane : Bool) : Nat → PC × Registers → PC × Registers
  | 0, c => c
  | n + 1, c => run lane n (step lane c)

@[simp] private theorem scratch_set (lane : Bool) (value : Nat) (r : Registers) :
    scratch lane (setScratch lane value r) = value := by
  cases lane <;> rfl

private theorem run_add (lane : Bool) (m n : Nat) (c : PC × Registers) :
    run lane (m + n) c = run lane n (run lane m c) := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih => rw [Nat.succ_add, run, run, ih]

private theorem copy_loop (lane : Bool) (n : Nat) (r : Registers) :
    run lane (4 * n + 1) (.testNext, { r with nextProof := n }) =
      (.creditNext, setScratch lane (scratch lane r + n)
        { r with nextProof := 0, proofList := r.proofList + n }) := by
  induction n generalizing r with
  | zero => cases lane <;> cases r <;> rfl
  | succ n ih =>
    let next := setScratch lane (scratch lane r + 1) { r with proofList := r.proofList + 1 }
    have loop : run lane 4 (.testNext, { r with nextProof := n + 1 }) =
        (.testNext, { next with nextProof := n }) := by
      cases lane <;> simp [run, step, next, setScratch, scratch]
    rw [show 4 * (n + 1) + 1 = 4 + (4 * n + 1) by omega, run_add, loop, ih next]
    cases lane <;> cases r <;> simp [next, setScratch, scratch, Nat.add_assoc, Nat.add_comm 1 n]

private theorem restore_loop (lane : Bool) (n : Nat) (r : Registers) :
    run lane (3 * n + 2) (.creditNext, setScratch lane n r) =
      (.reader, setScratch lane 0 { r with nextProof := r.nextProof + n + 1 }) := by
  induction n generalizing r with
  | zero => cases lane <;> cases r <;> simp [run, step, scratch, setScratch]
  | succ n ih =>
    let next := { r with nextProof := r.nextProof + 1 }
    have loop : run lane 3 (.creditNext, setScratch lane (n + 1) r) =
        (.creditNext, setScratch lane n next) := by
      cases lane <;> simp [run, step, next, setScratch, scratch]
    rw [show 3 * (n + 1) + 2 = 3 + (3 * n + 2) by omega, run_add, loop, ih next]
    simp [next, Nat.add_assoc, Nat.add_comm 1 n]

/-- With an empty proof list, either scratch lane copies the candidate,
restores and increments the candidate counter, and clears both scratches. -/
theorem fresh_empty (lane : Bool) (r : Registers)
    (hpl : r.proofList = 0) (h1 : r.scratch1 = 0) (h2 : r.scratch2 = 0) :
    run lane (7 * r.nextProof + 4) (.fresh, r) =
      (.reader, { r with nextProof := r.nextProof + 1, proofList := r.nextProof }) := by
  let n := r.nextProof
  have copy := copy_loop lane n r
  have eq : ({r with nextProof := n} : Registers) = r := by cases r; rfl
  rw [eq] at copy
  have clear : scratch lane r = 0 := by cases lane <;> simp [scratch, h1, h2]
  rw [clear, Nat.zero_add, hpl, Nat.zero_add] at copy
  have restore := restore_loop lane n { r with nextProof := 0, proofList := n }
  rw [show 7 * r.nextProof + 4 = (4 * n + 1 + (3 * n + 2)) + 1 by dsimp [n]; omega]
  rw [run, step, ite_eq_left hpl, run_add, copy, restore]
  cases lane <;> cases r <;> simp_all [n, setScratch]

/-- A nonempty proof list just debits one entry and proceeds to the reader. -/
theorem fresh_nonempty (lane : Bool) (r : Registers) (h : r.proofList ≠ 0) :
    run lane 2 (.fresh, r) =
      (.reader, { r with proofList := r.proofList - 1 }) := by
  simp [run, step, h]

end PalomarI0469.Seed
