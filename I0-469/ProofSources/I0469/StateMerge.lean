module
public import I0469.TapeEncoding
public import I0469.Reference
public import I0469.Window

@[expose] public section
namespace PalomarI0469
open BinaryTape

set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

private def mergedState (q : Nat) : Nat := if q = 470 then 39 else q

private def project (c : Packed) : Packed := (mergedState c.1, c.2)

private def Aligned (c : Packed) : Prop :=
  (c.1 = 39 → c.2.1.testBit 0 = false) ∧
  (c.1 = 470 → c.2.1.testBit 0 = true)

private theorem ingress (q : Fin 471) (b : Bool) :
    (unmerged q b).all (fun (w, d, next) =>
      (next != 39 || (!w && d)) && (next != 470 || (w && d))) = true := by
  decide +revert +kernel

private theorem no_row (q : Nat) (b : Bool) (h : 469 ≤ q) : machine q b = none := by
  simp [machine, workingStates, Nat.not_lt.mpr h]

private theorem regular_row (q : Nat) (b : Bool)
    (h39 : q ≠ 39) (h470 : q ≠ 470) (hinlet : ¬ (q = 30 ∧ b = true)) :
    unmerged q b = machine q b := by
  cases b <;> simp_all [unmerged]

private theorem ingress_all (q : Nat) (b : Bool) :
    (unmerged q b).all (fun (w, d, next) =>
      (next != 39 || (!w && d)) && (next != 470 || (w && d))) = true := by
  by_cases h : q < 471
  · exact ingress ⟨q, h⟩ b
  · rw [regular_row q b (by omega) (by omega) (fun hq => by omega), no_row q b (by omega)]
    rfl

private theorem step_aligned {a b : Packed} (h : packedStep unmerged a = some b) :
    Aligned b := by
  obtain ⟨q, l, r⟩ := a
  have incoming := ingress_all q (r.testBit 0)
  cases row : unmerged q (r.testBit 0) with
  | none => simp only [packedStep, row, reduceCtorEq] at h
  | some rowData =>
    obtain ⟨w, d, next⟩ := rowData
    simp only [row, Option.all_some] at incoming
    cases d <;> cases w <;>
      simp only [packedStep, row, Option.some.injEq] at h <;>
      subst b <;> simp only [Aligned, pushBit_head] <;>
      simp_all

private theorem merge_false : machine 39 false = some (false, true, 55) := by decide +kernel
private theorem inlet_true : machine 30 true = some (true, true, 39) := by decide +kernel

private theorem merge_window (previous : Bool) :
    Window.run machine 3 ⟨39, [previous], [true]⟩ =
      some (if previous then ⟨40, [], [true, false]⟩ else ⟨74, [true, false], []⟩) := by
  cases previous <;> decide +kernel

private theorem steps_at_merge (l r : Nat) (read : r.testBit 0 = true) :
    packedRun machine 3 (39, l, r) =
      if l.testBit 0 then some (40, l / 2, pushBit true (pushBit false (r / 2)))
      else some (74, pushBit true l, r / 2) := by
  have hr : pushBit true (r / 2) = r := by simpa only [read] using pushBit_split r
  have start : (Window.mk 39 [l.testBit 0] [true]).extend (l / 2) (r / 2) = (39, l, r) := by
    simp only [Window.extend, List.foldr_cons, List.foldr_nil, pushBit_split, hr]
  have trace := Window.run_extend (merge_window (l.testBit 0)) (l / 2) (r / 2)
  rw [start] at trace
  cases bit : l.testBit 0
  · have hl : pushBit false (l / 2) = l := by simpa only [bit] using pushBit_split l
    simpa only [bit, Bool.false_eq_true, ite_false, Window.extend, List.foldr_cons,
      List.foldr_nil, hl] using trace
  · simpa only [bit, ite_true, Window.extend, List.foldr_cons, List.foldr_nil] using trace

private theorem never_split (q : Nat) (b : Bool) :
    (machine q b).all (fun row => row.2.2 != 470) = true := by
  have finite : ∀ i : Fin 469, ∀ read : Bool,
      (machine i read).all (fun row => row.2.2 != 470) = true := by decide +kernel
  by_cases h : q < 469
  · exact finite ⟨q, h⟩ b
  · rw [no_row q b (by omega)]
    rfl

/-- A reference step expands to one or three literal moves and preserves the tapes. -/
private theorem compiled_step {a b : Packed} (alignment : Aligned a)
    (h : packedStep unmerged a = some b) :
    ∃ moves, packedRun machine (moves + 1) (project a) = some (project b) := by
  obtain ⟨q, l, r⟩ := a
  by_cases h39 : q = 39
  · subst q
    cases bit : r.testBit 0
    · simp only [packedStep, bit, unmerged, show 39 ≠ 470 by decide, ite_false, Bool.false_eq_true,
        merge_false, Option.some.injEq] at h
      subst b
      exact ⟨0, by simp [packedRun, packedStep, project, mergedState, bit, merge_false]⟩
    · simp only [packedStep, bit, unmerged, show 39 ≠ 470 by decide, ite_false,
        ite_true, Option.some.injEq] at h
      subst b
      refine ⟨2, ?_⟩
      have leftBit : l.testBit 0 = false := alignment.1 rfl
      simpa only [project, mergedState, Prod.fst, Prod.snd, show 39 ≠ 470 by decide, show 74 ≠ 470 by decide, Bool.false_eq_true, ite_false, leftBit] using
        steps_at_merge l r bit
  by_cases h470 : q = 470
  · subst q
    cases bit : r.testBit 0
    · simp only [packedStep, bit, unmerged, ite_true, Bool.false_eq_true, ite_false,
        Option.some.injEq] at h
      subst b
      exact ⟨0, by simp [packedRun, packedStep, project, mergedState, bit, merge_false]⟩
    · simp only [packedStep, bit, unmerged, ite_true, Option.some.injEq] at h
      subst b
      refine ⟨2, ?_⟩
      have leftBit : l.testBit 0 = true := alignment.2 rfl
      simpa only [project, mergedState, Prod.fst, Prod.snd, show 40 ≠ 470 by decide, ite_false, ite_true, leftBit] using
        steps_at_merge l r bit
  by_cases inlet : q = 30 ∧ r.testBit 0 = true
  · obtain ⟨rfl, bit⟩ := inlet
    simp [packedStep, bit, unmerged] at h
    subst b
    exact ⟨0, by simp [packedRun, packedStep, project, mergedState, bit, inlet_true]⟩
  · have bound := never_split q (r.testBit 0)
    cases row : machine q (r.testBit 0) with
    | none =>
      simp only [packedStep, regular_row _ _ h39 h470 inlet, row, reduceCtorEq] at h
    | some rowData =>
      obtain ⟨w, d, next⟩ := rowData
      have next_ne : next ≠ 470 := by simpa only [row, Option.all_some, Prod.snd, bne_iff_ne] using bound
      cases d <;>
        simp only [packedStep, regular_row _ _ h39 h470 inlet, row, Option.some.injEq] at h <;>
        subst b <;>
        exact ⟨0, by simp only [packedRun, packedStep, project, mergedState, h470,
          next_ne, ite_false, row, Option.bind_some]⟩

private theorem compiled_terminal {a : Packed} (h : packedStep unmerged a = none) :
    packedStep machine (project a) = none := by
  obtain ⟨q, l, r⟩ := a
  have h39 : q ≠ 39 := by
    rintro rfl
    cases bit : r.testBit 0 <;> simp [packedStep, unmerged, merge_false, bit] at h
  have h470 : q ≠ 470 := by
    rintro rfl
    cases bit : r.testBit 0 <;> simp [packedStep, unmerged, bit] at h
  have inlet : ¬ (q = 30 ∧ r.testBit 0 = true) := by
    rintro ⟨rfl, bit⟩
    simp [packedStep, unmerged, bit] at h
  simpa only [packedStep, project, mergedState, h470, Prod.fst, Prod.snd, ite_false,
    regular_row _ _ h39 h470 inlet] using h

private def HaltsAt (M : TMN) (c : Packed) (n : Nat) : Prop :=
  ∃ d, packedRun M n c = some d ∧ packedStep M d = none

private theorem haltsAt_iff (M : TMN) (c : Conf) :
    (∃ n, HaltsAt M (pack c) n) ↔ Halts M c := by
  constructor
  · rintro ⟨n, d, trace, terminal⟩
    rw [← pack_run] at trace
    cases result : run M n c with
    | none => simp [result] at trace
    | some e =>
      simp only [result, Option.map_some, Option.some.injEq] at trace
      subst d
      rw [← pack_step] at terminal
      exact ⟨e, ⟨n, result⟩, by simpa using terminal⟩
  · rintro ⟨d, ⟨n, trace⟩, terminal⟩
    exact ⟨n, pack d, by rw [← pack_run, trace]; rfl, by rw [← pack_step, terminal]; rfl⟩

private theorem finish_after {M : TMN} {c d : Packed} {k n : Nat}
    (segment : packedRun M k c = some d) (finish : HaltsAt M c n) :
    k ≤ n ∧ HaltsAt M d (n - k) := by
  obtain ⟨last, trace, terminal⟩ := finish
  have h : k ≤ n := by
    by_cases good : k ≤ n
    · exact good
    have lt : n + 1 ≤ k := by omega
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le lt
    rw [hm, Nat.add_assoc, packedRun_add, trace] at segment
    have dead : packedRun M (1 + m) last = none := by
      rw [Nat.add_comm]
      simp [packedRun, terminal]
    simp [dead] at segment
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  refine ⟨h, last, ?_, terminal⟩
  simpa [packedRun_add, segment] using trace

private theorem run_compiled {n : Nat} {a b : Packed} (initial : Aligned a)
    (ran : packedRun unmerged n a = some b) : ∃ k, packedRun machine k (project a) = some (project b) := by
  induction n generalizing a with
  | zero =>
    have same := Option.some.inj ran
    subst b
    exact ⟨0, rfl⟩
  | succ n ih =>
    cases edge : packedStep unmerged a with
    | none => simp [packedRun, edge] at ran
    | some mid =>
      obtain ⟨moves, first⟩ := compiled_step initial edge
      obtain ⟨k, rest⟩ := ih (step_aligned edge) (by simpa [packedRun, edge] using ran)
      exact ⟨moves + 1 + k, join first rest⟩

/-- The merge preserves the entire endpoint of any reference replay
between two decoder entries. -/
theorem compiled_between_roots {n l r l' r' : Nat}
    (ran : packedRun unmerged n (root, l, r) = some (root, l', r')) :
    ∃ k, packedRun machine k (root, l, r) = some (root, l', r') := by
  simpa only [project, mergedState, Prod.fst, Prod.snd, show root ≠ 470 by decide +kernel, ite_false] using
    run_compiled (by simp [Aligned, root]) ran

private theorem halts_compiled_forward (n : Nat) (a : Packed) (alignment : Aligned a)
    (h : HaltsAt unmerged a n) : ∃ k, HaltsAt machine (project a) k := by
  obtain ⟨b, trace, terminal⟩ := h
  obtain ⟨k, run⟩ := run_compiled alignment trace
  exact ⟨k, project b, run, compiled_terminal terminal⟩

private theorem halts_compiled_reverse (n : Nat) (a : Packed) (alignment : Aligned a)
    (h : HaltsAt machine (project a) n) : ∃ k, HaltsAt unmerged a k := by
  induction n using Nat.strongRecOn generalizing a with
  | ind n ih =>
    cases step : packedStep unmerged a with
    | none => exact ⟨0, a, rfl, step⟩
    | some b =>
      obtain ⟨moves, segment⟩ := compiled_step alignment step
      obtain ⟨_, rest⟩ := finish_after segment h
      obtain ⟨k, d, trace, terminal⟩ :=
        ih (n - (moves + 1)) (by omega) b (step_aligned step) rest
      exact ⟨k + 1, d, by simp [packedRun, step, trace], terminal⟩

private theorem halts_at_aligned {c : Conf} (h : Aligned (pack c))
    (eq : project (pack c) = pack c) : Halts machine c ↔ Halts unmerged c := by
  rw [← haltsAt_iff, ← haltsAt_iff]
  constructor
  · rintro ⟨n, trace⟩
    have projected : HaltsAt machine (project (pack c)) n := by simpa only [eq] using trace
    exact halts_compiled_reverse n (pack c) h projected
  · rintro ⟨n, trace⟩
    simpa only [eq] using halts_compiled_forward n (pack c) h trace

/-- The exact binary merge preserves blank-tape halting of the rehomed S32 reference. -/
theorem halts_iff_unmerged : Halts machine blank ↔ Halts unmerged blank :=
  halts_at_aligned (by simp [Aligned, pack, blank, zc]) rfl

/-- The same alignment argument applies at the common decoder root. -/
theorem halts_from_root_iff_unmerged (l r : List Bool) :
    Halts machine (zc root l r) ↔ Halts unmerged (zc root l r) :=
  halts_at_aligned (by simp [Aligned, pack, zc, root]) rfl

end PalomarI0469
