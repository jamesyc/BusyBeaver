module
public import I0469.ArithmeticDispatch
public import I0469.ArithmeticDecrement
public import I0469.LiteralRouting

@[expose] public section
namespace PalomarI0469.ArithmeticMachine

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open I0451.Arithmetization
open ArithmeticHalting (table)
open Runtime Decoder

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

local notation "Runs" => ModelReaches table

attribute [local irreducible] modelConfig modelFromLeft modelRepeat trace

/-- An exact decoder window for the literal table runs with any
arithmetic-model suffix. -/
theorem decode_right {port : Nat} {word : List Bool}
    (path : Path canonicalDecoder canonicalRank root word port)
    (right : rightExit port = true) (stopped : commonPort port = true) (r : V) :
    Runs (modelConfig root 1 (modelPack word r))
      (modelConfig port (modelPack word.reverse 1) r) := by
  obtain ⟨n, ran⟩ := (literal_window (numeric_window path right [true]) stopped).run
  have trace := window_run ran (0 : V) r
  have marker : modelPush true (0 : V) = 1 := by simp [modelPush]
  change I0451.Arithmetization.trace table (n : V)
    (modelConfig root (modelPack [true] 0) (modelPack word r)) =
      modelConfig port (modelPack (word.reverse ++ [true]) 0) (modelPack [] r) at trace
  exact ⟨n, by simpa only [modelPack_append, modelPack_cons, modelPack_nil, marker] using trace⟩

private theorem flag (op : RegisterOp) (i : Fin 8) :
    machine (issueControl op (i.val + 1)) true = some (true, true, issueControl op i.val) := by
  cases op <;> decide +revert +kernel

private theorem separator (op : RegisterOp) (i : Fin 9) :
    machine (issueControl op i.val) false = some (false, true, selectPort) := by
  cases op <;> decide +revert +kernel

private theorem issue_ports (op : RegisterOp) (i : Fin 9) :
    rightExit (issueControl op i.val) = true ∧ commonPort (issueControl op i.val) = true := by
  cases op <;> decide +revert +kernel

private theorem count_flags (op : RegisterOp) {i m : Nat} (bounded : i < 9) (ready : m ≤ i) (l r : V) :
    Runs (modelConfig (issueControl op i) l (modelPack (List.replicate m true) r))
      (modelConfig (issueControl op (i - m)) (modelPack (List.replicate m true) l) r) := by
  induction m generalizing i l with
  | zero => exact ModelReaches.refl table _
  | succ m ih =>
    cases i with
    | zero => omega
    | succ i =>
      rw [show i + 1 - (m + 1) = i - m by omega]
      rw [List.replicate_succ']
      simp only [modelPack_append, modelPack_cons, modelPack_nil]
      have shift : modelPack (List.replicate m true) (modelPush true r) =
          modelPush true (modelPack (List.replicate m true) r) := by
        rw [← modelRepeat_nat, ← modelRepeat_nat, modelRepeat_push]
      rw [shift]
      exact (ModelReaches.right (row_transition (flag op ⟨i, by omega⟩)) l _).trans
        (ih (i := i) (by omega) (by omega) (modelPush true l))

theorem issued (op : RegisterOp) {i m : Nat} {word : List Bool} (bounded : i < 9) (ready : m ≤ i)
    (path : Path canonicalDecoder canonicalRank root word (issueControl op i)) (r : V) :
    Runs (modelConfig root 1 (modelPack (word ++ List.replicate m true) r))
      (modelConfig (issueControl op (i - m)) (modelPack (word ++ List.replicate m true).reverse 1) r) := by
  have ports := issue_ports op ⟨i, bounded⟩
  simp only [List.reverse_append, List.reverse_replicate, modelPack_append]
  exact (decode_right path ports.1 ports.2 _).trans (count_flags op bounded ready (modelPack word.reverse 1) r)

theorem select_pass (op : RegisterOp) {i m : Nat} {word : List Bool} (bounded : i < 9) (ready : m ≤ i)
    (path : Path canonicalDecoder canonicalRank root word (issueControl op i))
    (gap n : V) (ns : List V) (value r : V) :
    Runs (modelConfig root 1 (modelPack (word ++ List.replicate m true)
      (modelRepeat false (gap + 1 + 1 + 1 + 1)
        (modelBlocks ((n :: ns) ++ [value]) (modelPush false r)))))
      (modelConfig root 1 (modelPack (word ++ List.replicate (m + 1) true)
        (modelRepeat false (gap + 1 + 1 + 1)
          (modelBlocks (n :: ns) (modelPush false (modelBlocks [value] r)))))) := by
  let flags := word ++ List.replicate m true
  let before := modelRepeat false (gap + 1 + 1) (modelBlocks ((n :: ns) ++ [value]) (modelPush false r))
  let after := modelRepeat false (gap + 1 + 1 + 1)
    (modelBlocks (n :: ns) (modelPush false (modelBlocks [value] r)))
  have issue := issued op bounded ready path (modelPush false (modelPush false before))
  have enter := ModelReaches.right (row_transition (separator op ⟨i - m, by omega⟩))
    (modelPack flags.reverse (1 : V)) (modelPush false before)
  have shift := select_preceding gap n ns value (modelPush false (modelPack flags.reverse 1)) r
  have safe : SafeDispatch 0 flags.reverse := by
    simpa [flags, List.reverse_append] using (canonical_safe_dispatch path).ones m
  have back := append_flag safe after
  rw [List.replicate_succ', ← List.append_assoc]
  simpa only [flags, before, after, List.reverse_reverse, modelPack_append, modelPack_cons, modelPack_nil,
    modelRepeat_succ false (gap + 1 + 1 + 1), modelRepeat_succ false (gap + 1 + 1)] using
    issue.trans (enter.trans (shift.trans back))

theorem issue_increment {i : Nat} (bounded : i < 9) (l r : V) :
    Runs (modelConfig (issueControl .inc i) l (modelPack (List.replicate i true) (modelPush true r)))
      (modelConfig incrementPort (modelPack (List.replicate i true) l) (modelPush true r)) := by
  have port : issueControl .inc 0 = incrementPort := by decide +kernel
  simpa only [Nat.sub_self, port] using count_flags .inc bounded (Nat.le_refl i) l (modelPush true r)

theorem issue_decrement {i : Nat} (bounded : i < 9) (l r : V) :
    Runs (modelConfig (issueControl .dec i) l (modelPack (List.replicate i true) (modelPush true r)))
      (modelConfig decrementEntry (modelPack (List.replicate (i + 1) true) l) r) := by
  have start : machine (issueControl .dec 0) true = some (true, true, decrementEntry) := by decide +kernel
  have flags := count_flags .dec bounded (Nat.le_refl i) l (modelPush true r)
  rw [Nat.sub_self] at flags
  exact flags.trans (ModelReaches.right (row_transition start) (modelPack (List.replicate i true) l) r)

end PalomarI0469.ArithmeticMachine
