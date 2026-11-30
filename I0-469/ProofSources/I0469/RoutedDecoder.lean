module
public import I0469.CanonicalDecoderData
public import I0469.Reference

@[expose] public section
namespace PalomarI0469.Decoder

set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

theorem routing_edges :
    ∀ (i : Fin frontierCount) (bit : Bool),
      edgeOK canonicalMachine unmerged commonPort canonicalRank 5 frontier successor i bit =
        true := by
  decide +kernel

private theorem common_rows_cert (i : Fin canonicalLimit) (bit : Bool) :
    commonPort i = true →
      (¬ (i.val = incrementPort ∧ bit = true) → canonicalMachine i bit = unmerged i bit) ∧
      (unmerged i bit).all (fun (write, right, next) =>
        commonPort next || (next == root && (write && right))) = true := by
  decide +revert +kernel

private theorem common_bound {q : Nat} (port : commonPort q = true) : q < canonicalLimit := by
  simp only [commonPort, Bool.and_eq_true, decide_eq_true_eq] at port
  exact port.1

/-- The shared recurrent runtime rows agree away from the INC strobe. -/
theorem common_runtime_row {q : Nat} {bit : Bool} (port : commonPort q = true)
    (regular : ¬ (q = incrementPort ∧ bit = true)) :
    canonicalMachine q bit = unmerged q bit :=
  (common_rows_cert ⟨q, common_bound port⟩ bit port).1 regular

/-- The only entry into the decoder from a common runtime control is a
rightward transition writing its left-hand marker. -/
theorem common_runtime_target {q next : Nat} {bit write right : Bool}
    (port : commonPort q = true) (row : unmerged q bit = some (write, right, next)) :
    commonPort next = true ∨ (next = root ∧ write = true ∧ right = true) := by
  have check := (common_rows_cert ⟨q, common_bound port⟩ bit port).2
  simpa only [row, Option.all_some, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] using check

theorem strobe_rows :
    canonicalMachine incrementPort true = some (true, true, canonicalIncrementEntry) ∧
    unmerged incrementPort true = some (true, true, incrementScan) := by
  decide +kernel

private def initialIndex : Fin frontierCount := ⟨0, by decide⟩

private theorem marked_frontier : frontier initialIndex = ⟨⟨root, [true]⟩, ⟨root, [true]⟩⟩ := by
  decide +kernel

private theorem positive_run {M : BinaryTape.TMN} {n : Nat} {start finish : Packed}
    (run : packedRun M n start = some finish)
    (initial : commonPort start.1 = false) (final : commonPort finish.1 = true) : 0 < n := by
  cases n with
  | zero =>
    have eq : start = finish := Option.some.inj run
    rw [← eq, initial] at final
    contradiction
  | succ n => exact Nat.zero_lt_succ n

/-- Both machines stop at the common port before taking any runtime step. -/
theorem routed_first_port (left right : Nat) :
    ∃ finish, commonPort finish.1 = true ∧
      BeforePort canonicalMachine commonPort (root, pushBit true left, right) finish ∧
      BeforePort unmerged commonPort (root, pushBit true left, right) finish := by
  have paired := route routing_edges initialIndex left right
  rw [marked_frontier] at paired
  exact paired

/-- The canonical and rehomed routed decoders reach the same common runtime
port with exactly the same full tape, for every tape at the marked root. -/
theorem routed_decode (left right : Nat) :
    ∃ n m finish, 0 < n ∧ 0 < m ∧ commonPort finish.1 = true ∧
      packedRun canonicalMachine n (root, pushBit true left, right) = some finish ∧
      packedRun unmerged m (root, pushBit true left, right) = some finish := by
  obtain ⟨finish, port, old, new⟩ := routed_first_port left right
  obtain ⟨n, source⟩ := old.run
  obtain ⟨m, target⟩ := new.run
  have notPort : commonPort root = false := by decide +kernel
  exact ⟨n, m, finish, positive_run source notPort port, positive_run target notPort port,
    port, source, target⟩

end PalomarI0469.Decoder
