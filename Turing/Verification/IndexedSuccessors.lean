module
public import Turing.Verification.Interval
public import Std

/-! Closure of a finite graph stored by index. An edge may point to an alias
of its stored representative. The caller proves aliases have the same outgoing
edges. A missing row is a failure, while a present empty row is terminal. -/
@[expose] public section
namespace Turing.Verification.IndexedSuccessors

universe u

variable {α : Type u}

/-- Check the target indices for a terminal, unary or binary row. -/
def checkRow (accept : Nat → α → Bool) : Option (List α) → Bool
  | some [] => true
  | some [x] => accept 0 x
  | some [x,y] => accept 0 x && accept 1 y
  | _ => false

def nodes (roots : List α) (count : Nat) (row : Nat → Option (List α)) : List α :=
  roots ++ (List.range count).flatMap fun i => (row i).getD []

private theorem accepted {accept : Nat → α → Bool} {xs : List α}
    (valid : checkRow accept (some xs) = true) {x : α} (inside : x ∈ xs) :
    ∃ side, accept side x = true := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c,rest⟩⟩⟩
  · simp at inside
  · simp only [List.mem_singleton] at inside
    subst x
    exact ⟨0, valid⟩
  · obtain rfl | rfl := (List.mem_cons.mp inside).imp id List.mem_singleton.mp
    · exact ⟨0, (Bool.and_eq_true_iff.mp valid).1⟩
    · exact ⟨1, (Bool.and_eq_true_iff.mp valid).2⟩
  · simp [checkRow] at valid

/-- The relation of roots and raw successors is closed under the actual step
function. Row checks may be established with any interval leaf size. -/
theorem closed {roots : List α} {count : Nat} {step : α → Option (List α)}
    {row : Nat → Option (List α)} {accept : Nat → Nat → α → Bool}
    (valid : Interval (fun i => checkRow (accept i) (row i)) 0 count)
    (root : ∀ x ∈ roots, ∃ i < count, step x = row i)
    (target : ∀ i side x, accept i side x = true → ∃ j < count, step x = row j)
    {x : α} (hx : x ∈ nodes roots count row) :
    ∃ next, step x = some next ∧ ∀ y ∈ next, y ∈ nodes roots count row := by
  have locate : ∃ i < count, step x = row i := by
    rcases List.mem_append.mp hx with start | inside
    · exact root x start
    · obtain ⟨i, hi, inside⟩ := List.mem_flatMap.mp inside
      have checked : checkRow (accept i) (row i) = true :=
        valid i (Nat.zero_le _) (List.mem_range.mp hi)
      cases h : row i with
      | none => simp [h] at inside
      | some xs =>
        obtain ⟨side, hit⟩ := accepted (h ▸ checked) (by simpa only [h, Option.getD_some] using inside)
        exact target i side x hit
  obtain ⟨i, hi, same⟩ := locate
  cases h : row i with
  | none =>
    have checked : checkRow (accept i) (row i) = true := valid i (Nat.zero_le _) hi
    simp [h, checkRow] at checked
  | some xs =>
    refine ⟨xs, same.trans h, fun y hy => List.mem_append.mpr (.inr ?_)⟩
    exact List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, by simpa only [h, Option.getD_some] using hy⟩

end Turing.Verification.IndexedSuccessors
