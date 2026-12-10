module
public import Std

/-! Kernel-reducible closure checks for small, partially decoded graphs. -/
@[expose] public section
namespace Turing.Verification.Worklist

variable {α : Type} [DecidableEq α]

/-- Check a pending worklist while skipping previously visited nodes. -/
def visit (next : α → Option (List α)) : Nat → List α → List α → Bool
  | _, _, [] => true
  | 0, _, _ :: _ => false
  | fuel + 1, seen, x :: rest =>
    if x ∈ seen then visit next fuel seen rest else
    match next x with
    | none => false
    | some children => visit next fuel (x :: seen) (children ++ rest)

/-- Check all nodes reachable from a start. A missing row or exhausted fuel fails. -/
def check (next : α → Option (List α)) (fuel : Nat) (start : α) : Bool :=
  visit next fuel [] [start]

private theorem visit_closed {next : α → Option (List α)} {fuel : Nat} {seen pending : List α}
    (ok : visit next fuel seen pending = true)
    (ready : ∀ x ∈ seen, ∃ cs, next x = some cs ∧ ∀ y ∈ cs, y ∈ seen ∨ y ∈ pending) :
    ∃ nodes : List α, (∀ x ∈ nodes, ∃ cs, next x = some cs ∧ ∀ y ∈ cs, y ∈ nodes) ∧
      ∀ x, x ∈ seen ∨ x ∈ pending → x ∈ nodes := by
  induction fuel generalizing seen pending with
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
        obtain ⟨nodes, closed, incl⟩ := ih (by simpa [visit, old] using ok)
          (fun z hz => (ready z hz).imp fun _ ⟨row, edges⟩ => ⟨row, fun y hy => keep y (edges y hy)⟩)
        exact ⟨nodes, closed, fun y h => incl y (keep y h)⟩
      · cases row : next x with
        | none => simp [visit, old, row] at ok
        | some cs =>
          have keep (y : α) : y ∈ seen ∨ y ∈ x :: rest → y ∈ x :: seen ∨ y ∈ cs ++ rest := by
            simp only [List.mem_cons, List.mem_append]; grind
          obtain ⟨nodes, closed, incl⟩ := ih (by simpa [visit, old, row] using ok) (by
            intro z hz
            rcases List.mem_cons.mp hz with rfl | prev
            · exact ⟨cs, row, fun y hy => .inr (List.mem_append_left _ hy)⟩
            · obtain ⟨ns, eq, edges⟩ := ready z prev
              exact ⟨ns, eq, fun y hy => keep y (edges y hy)⟩)
          exact ⟨nodes, closed, fun y h => incl y (keep y h)⟩

/-- A successful check supplies a finite closed relation containing the initial node. -/
theorem check_sound {next : α → Option (List α)} {fuel start} (ok : check next fuel start = true) :
    ∃ nodes : List α, (∀ x ∈ nodes, ∃ cs, next x = some cs ∧ ∀ y ∈ cs, y ∈ nodes) ∧ start ∈ nodes := by
  change visit next fuel [] [start] = true at ok
  obtain ⟨nodes, closed, incl⟩ := visit_closed ok (by simp)
  exact ⟨nodes, closed, incl start (by simp)⟩

end Turing.Verification.Worklist
