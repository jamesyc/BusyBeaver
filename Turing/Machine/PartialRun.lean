module

public import Std

/-! Finite runs of deterministic partial transition systems. -/

@[expose] public section

namespace Turing.PartialRun

variable {α : Type u} {β : Type v}

/-- Apply the transition (n) times, returning `none` after the first undefined step. -/
def advance (next : α → Option α) (start : α) : Nat → Option α :=
  Nat.rec (some start) (fun _ previous => previous.bind next)

@[simp] theorem advance_zero (next : α → Option α) (start : α) :
    advance next start 0 = some start := rfl

@[simp] theorem advance_succ (next : α → Option α) (start : α) (n : Nat) :
    advance next start (n + 1) = (advance next start n).bind next := rfl

theorem advance_succ_left (next : α → Option α) (start : α) (n : Nat) :
    advance next start (n + 1) = (next start).bind (fun s => advance next s n) := by
  induction n with
  | zero => change next start = (next start).bind some; simp
  | succ n ih =>
    change (advance next start (n + 1)).bind next = _
    rw [ih, Option.bind_assoc]
    rfl

theorem advance_append (next : α → Option α) (start : α) (m n : Nat) :
    advance next start (m + n) = (advance next start m).bind (fun s => advance next s n) := by
  induction n with
  | zero => change advance next start m = (advance next start m).bind some; simp
  | succ n ih =>
    change (advance next start (m + n)).bind next = _
    rw [ih, Option.bind_assoc]
    rfl

theorem advance_join {next : α → Option α} {start middle finish : α} {m n : Nat}
    (first : advance next start m = some middle) (second : advance next middle n = some finish) :
    advance next start (m + n) = some finish := by
  rw [advance_append, first]
  exact second

/-- An absent configuration records an earlier undefined transition. -/
theorem none_iff (next : α → Option α) (start : α) (n : Nat) :
    advance next start n = none ↔
      ∃ m < n, ∃ s, advance next start m = some s ∧ next s = none := by
  induction n with
  | zero => change some start = none ↔ _; simp
  | succ n ih =>
    change (advance next start n).bind next = none ↔ _
    constructor
    · intro h
      cases e : advance next start n with
      | none =>
        obtain ⟨m, hm, s, hs, stop⟩ := ih.mp e
        exact ⟨m, Nat.lt_trans hm (Nat.lt_succ_self n), s, hs, stop⟩
      | some s =>
        exact ⟨n, Nat.lt_succ_self n, s, e, by simpa [e] using h⟩
    · rintro ⟨m, hm, s, hs, stop⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hm) with hlt | rfl
      · rw [ih.mpr ⟨m, hlt, s, hs, stop⟩]
        rfl
      · simpa [hs] using stop

/-- Remove a successful prefix of a run ending at an undefined transition. -/
theorem remaining_of_halted_run {next : α → Option α} {start middle finish : α} {k n : Nat}
    (initialRun : advance next start k = some middle) (ran : advance next start n = some finish)
    (stopped : next finish = none) : k ≤ n ∧ advance next middle (n - k) = some finish := by
  have bound : k ≤ n := Nat.le_of_not_gt fun later => by
    have missing := (none_iff next start k).mpr ⟨n, later, finish, ran, stopped⟩
    rw [initialRun] at missing
    cases missing
  refine ⟨bound, ?_⟩
  have entire := advance_append next start k (n - k)
  rw [Nat.add_sub_of_le bound, ran, initialRun] at entire
  exact entire.symm

/-- A projection that commutes with each transition commutes with every finite run. -/
theorem advance_map {next : α → Option α} {step : β → Option β} (project : α → β)
    (commutes : ∀ s, (next s).map project = step (project s)) (start : α) (n : Nat) :
    (advance next start n).map project = advance step (project start) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ((advance next start n).bind next).map project =
      (advance step (project start) n).bind step
    rw [← ih]
    cases e : advance next start n with
    | none => rfl
    | some s => exact commutes s

/-- Stop after a finite number of successful transitions. -/
def Halts (next : α → Option α) (start : α) : Prop :=
  ∃ n finish, advance next start n = some finish ∧ next finish = none

/-- A run halts precisely when some finite execution has no resulting state. -/
theorem halts_iff_exists_none {next : α → Option α} {start : α} :
    Halts next start ↔ ∃ n, advance next start n = none := by
  constructor
  · rintro ⟨n, finish, ran, stop⟩
    exact ⟨n + 1, (none_iff ..).mpr ⟨n, Nat.lt_succ_self _, finish, ran, stop⟩⟩
  · rintro ⟨n, stopped⟩
    obtain ⟨m, _, finish, ran, stop⟩ := (none_iff ..).mp stopped
    exact ⟨m, finish, ran, stop⟩

/-- A commuting step map preserves and reflects halting on each source state. -/
theorem halts_map_iff {next : α → Option α} {step : β → Option β} (project : α → β)
    (commutes : ∀ s, (next s).map project = step (project s)) (start : α) :
    Halts next start ↔ Halts step (project start) := by
  simp only [halts_iff_exists_none, ← advance_map project commutes, Option.map_eq_none_iff]

/-- Lift a one-step invariant through any successful run. -/
theorem invariant {next : α → Option α} {P : α → Prop}
    (step : ∀ {s t}, P s → next s = some t → P t) {start finish : α}
    (initial : P start) {n : Nat} (run : advance next start n = some finish) : P finish := by
  induction n generalizing start with
  | zero => cases Option.some.inj run; exact initial
  | succ n ih =>
    rw [advance_succ_left] at run
    cases h : next start with
    | none => simp [h] at run
    | some s => exact ih (step initial h) (by simpa [h] using run)

/-- Revisiting the same complete configuration after a positive number of steps
gives arbitrarily long runs and excludes a halt. -/
theorem not_halts_of_repeat {next : α → Option α} {s : α} {period : Nat}
    (positive : 0 < period) (loop : advance next s period = some s) : ¬ Halts next s := by
  have repeatRun (k : Nat) : advance next s (k * period) = some s := by
    induction k with
    | zero => simp only [Nat.zero_mul, advance_zero]
    | succ k ih => simpa only [Nat.succ_mul] using advance_join ih loop
  rintro ⟨n, terminal, run, stopped⟩
  have enough : n < (n + 1) * period := Nat.lt_of_lt_of_le (Nat.lt_succ_self n)
    (Nat.le_mul_of_pos_right _ positive)
  have absent := (none_iff next s _).mpr ⟨n, enough, terminal, run, stopped⟩
  rw [repeatRun] at absent
  contradiction

end Turing.PartialRun
