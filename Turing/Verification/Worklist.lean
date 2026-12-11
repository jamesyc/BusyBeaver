module
public import Std

/-! Kernel-reducible closure checks for small, partially decoded graphs. -/
@[expose] public section
namespace Turing.Verification.Worklist

universe u

variable {α : Type u} [DecidableEq α]

/-- Diagnostics retain the visited set and unfinished frontier so a caller can
report a decoding error or resume a search with a larger budget. -/
inductive Result (α : Type u) where
  | closed (visited : List α) (processed : Nat)
  | missingRow (node : α) (visited pending : List α) (processed : Nat)
  | exhausted (visited pending : List α) (processed : Nat)
  deriving Repr, DecidableEq

def Result.isClosed : Result α → Bool
  | .closed _ _ => true
  | _ => false

/-- Number of queue entries removed, including duplicates and missing rows. -/
def Result.processed : Result α → Nat
  | .closed _ count | .missingRow _ _ _ count | .exhausted _ _ count => count

/-- Continue a worklist with an existing cumulative removal count. -/
def visitFrom (next : α → Option (List α)) : Nat → Nat → List α → List α → Result α
  | _, processed, seen, [] => .closed seen processed
  | 0, processed, seen, pending@(_ :: _) => .exhausted seen pending processed
  | fuel + 1, processed, seen, x :: rest =>
    if x ∈ seen then visitFrom next fuel (processed + 1) seen rest else
    match next x with
    | none => .missingRow x seen rest (processed + 1)
    | some children => visitFrom next fuel (processed + 1) (x :: seen) (children ++ rest)

/-- Fuel counts worklist removals, including duplicates already in `seen`.
An empty frontier succeeds even at zero fuel. The counter records work performed
by this call; `resume` preserves the previous counter when continuing a search. -/
def visit (next : α → Option (List α)) (fuel : Nat) (seen pending : List α) : Result α :=
  visitFrom next fuel 0 seen pending

/-- Inspect every reachable node, distinguishing fuel exhaustion from a missing row. -/
def inspect (next : α → Option (List α)) (fuel : Nat) (start : α) : Result α :=
  visit next fuel [] [start]

/-- The Boolean projection is convenient for kernel-reducible certificates. -/
def check (next : α → Option (List α)) (fuel : Nat) (start : α) : Bool :=
  (inspect next fuel start).isClosed

/-- Resume exactly the unfinished frontier after fuel exhaustion. A missing row
can also be retried after adding its missing row. Previously visited rows are not
read again, so the supplied decoder must agree on those rows; use `inspect` to
check a different graph from the start. -/
def resume (next : α → Option (List α)) (fuel : Nat) : Result α → Result α
  | result@(.closed _ _) => result
  | .missingRow node seen rest processed => visitFrom next fuel processed seen (node :: rest)
  | .exhausted seen pending processed => visitFrom next fuel processed seen pending

private theorem visit_closed {next : α → Option (List α)} {fuel processed : Nat} {seen pending : List α}
    (ok : (visitFrom next fuel processed seen pending).isClosed = true)
    (ready : ∀ x ∈ seen, ∃ cs, next x = some cs ∧ ∀ y ∈ cs, y ∈ seen ∨ y ∈ pending) :
    ∃ nodes : List α, (∀ x ∈ nodes, ∃ cs, next x = some cs ∧ ∀ y ∈ cs, y ∈ nodes) ∧
      ∀ x, x ∈ seen ∨ x ∈ pending → x ∈ nodes := by
  induction fuel generalizing processed seen pending with
  | zero =>
    cases pending with
    | nil => exact ⟨seen, by simpa using ready, by simp⟩
    | cons => contradiction
  | succ fuel ih =>
    cases pending with
    | nil => exact ⟨seen, by simpa using ready, by simp⟩
    | cons x rest =>
      by_cases old : x ∈ seen
      · have keep (y : α) : y ∈ seen ∨ y ∈ x :: rest → y ∈ seen ∨ y ∈ rest := by
          simp only [List.mem_cons]; grind
        obtain ⟨nodes, closed, incl⟩ := ih (by simpa [visitFrom, old] using ok)
          (fun z hz => (ready z hz).imp fun _ ⟨row, edges⟩ => ⟨row, fun y hy => keep y (edges y hy)⟩)
        exact ⟨nodes, closed, fun y h => incl y (keep y h)⟩
      · cases row : next x with
        | none => simp [visitFrom, old, row, Result.isClosed] at ok
        | some cs =>
          have keep (y : α) : y ∈ seen ∨ y ∈ x :: rest → y ∈ x :: seen ∨ y ∈ cs ++ rest := by
            simp only [List.mem_cons, List.mem_append]; grind
          obtain ⟨nodes, closed, incl⟩ := ih (by simpa [visitFrom, old, row, Result.isClosed] using ok) (by
            intro z hz
            rcases List.mem_cons.mp hz with rfl | prev
            · exact ⟨cs, row, fun y hy => .inr (List.mem_append_left _ hy)⟩
            · obtain ⟨ns, eq, edges⟩ := ready z prev
              exact ⟨ns, eq, fun y hy => keep y (edges y hy)⟩)
          exact ⟨nodes, closed, fun y h => incl y (keep y h)⟩

/-- A successful check supplies a finite closed relation containing the initial node. -/
theorem check_sound {next : α → Option (List α)} {fuel start} (ok : check next fuel start = true) :
    ∃ nodes : List α, (∀ x ∈ nodes, ∃ cs, next x = some cs ∧ ∀ y ∈ cs, y ∈ nodes) ∧ start ∈ nodes := by
  change (visitFrom next fuel 0 [] [start]).isClosed = true at ok
  obtain ⟨nodes, closed, incl⟩ := visit_closed ok (by simp)
  exact ⟨nodes, closed, incl start (by simp)⟩

end Turing.Verification.Worklist
