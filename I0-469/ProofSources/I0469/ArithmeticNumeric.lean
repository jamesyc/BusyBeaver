module
public import I0469.ArithmeticIssue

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

noncomputable def modelFrame (word : List Bool) (gap : V) (bank : List V) : V :=
  modelConfig root 1 (modelPack word (modelRepeat false gap (modelBlocks bank 0)))

private noncomputable def modelSelector (word : List Bool) (m : Nat) (gap : V)
    (before after : List V) (tail : V) : V :=
  modelConfig root 1 (modelPack (word ++ List.replicate m true)
    (modelRepeat false gap (modelBlocks before (modelPush false (modelBlocks after tail)))))

private theorem selector_many (op : RegisterOp) {i : Nat} {word : List Bool} (bound : i < 9)
    (path : Path canonicalDecoder canonicalRank root word (issueControl op i))
    (gap n : V) (ns todo done : List V) (m : Nat) (enough : m + todo.length ≤ i + 1) (tail : V) :
    Runs (modelSelector word m (gap + (todo.length : V) + 1 + 1 + 1) ((n :: ns) ++ todo.reverse) done tail)
      (modelSelector word (m + todo.length) (gap + 1 + 1 + 1) (n :: ns) (todo.reverse ++ done) tail) := by
  induction todo generalizing m done with
  | nil =>
    simpa only [List.length_nil, Nat.cast_zero, add_zero, Nat.add_zero, List.reverse_nil,
      List.append_nil, List.nil_append] using (ModelReaches.refl table
        (modelSelector word m (gap + 1 + 1 + 1) (n :: ns) done tail))
  | cons value rest ih =>
    have available : m ≤ i := by simp only [List.length_cons] at enough; omega
    have remaining : m + 1 + rest.length ≤ i + 1 := by simp only [List.length_cons] at enough; omega
    have pass := select_pass op bound available path (gap + (rest.length : V)) n (ns ++ rest.reverse)
      value (modelBlocks done tail)
    have flags : m + (value :: rest).length = m + 1 + rest.length := by simp only [List.length_cons]; omega
    have shift : ((n :: ns) ++ (value :: rest).reverse) = (n :: (ns ++ rest.reverse)) ++ [value] := by
      simp only [List.reverse_cons, List.cons_append, List.append_assoc]
    have moved : modelBlocks (value :: done) tail = modelBlocks [value] (modelBlocks done tail) :=
      modelBlocks_append [value] done tail
    have progress : Runs
        (modelSelector word m (gap + ((value :: rest).length : V) + 1 + 1 + 1) ((n :: ns) ++ (value :: rest).reverse) done tail)
        (modelSelector word (m + 1) (gap + (rest.length : V) + 1 + 1 + 1) ((n :: ns) ++ rest.reverse) (value :: done) tail) := by
      simpa only [modelSelector, List.length_cons, Nat.cast_succ, ← add_assoc, shift, List.cons_append,
        moved] using pass
    simpa only [flags, List.reverse_cons, List.append_assoc, List.singleton_append] using
      progress.trans (ih (value :: done) (m + 1) remaining)

private theorem prepare (op : RegisterOp) {i : Nat} {word : List Bool} (bound : i < 9)
    (path : Path canonicalDecoder canonicalRank root word (issueControl op i))
    (gap n value : V) (ns suffix : List V) (rank : suffix.length = i) :
    Runs (modelFrame word (gap + (i : V) + 1 + 1 + 1 + 1) ((n :: ns) ++ value :: suffix))
      (modelConfig (issueControl op i) (modelPack word.reverse 1)
        (modelPack (List.replicate (i + 1) true) (modelPush false
          (modelRepeat false (gap + 1 + 1)
            (modelBlocks (n :: ns) (modelPush false (modelBlocks (value :: suffix) 0))))))) := by
  have passes := selector_many op bound path gap n ns (value :: suffix).reverse [] 0
    (by simp [rank]) (0 : V)
  simp only [List.length_reverse, List.length_cons, rank, Nat.cast_succ, ← add_assoc,
    Nat.zero_add, List.reverse_reverse, List.append_nil] at passes
  have entry := issued op (m := 0) bound (Nat.zero_le i) path
    (modelPack (List.replicate (i + 1) true) (modelPush false
      (modelRepeat false (gap + 1 + 1) (modelBlocks (n :: ns) (modelPush false (modelBlocks (value :: suffix) 0))))))
  simp only [List.replicate_zero, List.append_nil, Nat.sub_zero] at entry
  have start : modelSelector word 0 (gap + (i : V) + 1 + 1 + 1 + 1) ((n :: ns) ++ value :: suffix) [] 0 =
      modelFrame word (gap + (i : V) + 1 + 1 + 1 + 1) ((n :: ns) ++ value :: suffix) := by
    simp only [modelSelector, modelFrame, List.replicate_zero, List.append_nil, modelBlocks, modelPush_false_zero]
  rw [start] at passes
  refine passes.trans ?_
  simpa only [modelSelector, modelPack_append, modelRepeat_succ false (gap + 1 + 1)] using entry

theorem increment_model {i : Nat} {word : List Bool} (bound : i < 9)
    (path : Path canonicalDecoder canonicalRank root word (issueControl .inc i))
    (gap n value : V) (ns suffix : List V) (rank : suffix.length = i) :
    Runs (modelFrame word (gap + (i : V) + 1 + 1 + 1 + 1) ((n :: ns) ++ value :: suffix))
      (modelFrame (addressCarry word.reverse).reverse (gap + (i : V) + 1 + 1 + 1 + 1)
        ((n :: ns) ++ (value + 1) :: suffix)) := by
  let tail := modelBlocks (value :: suffix) (0 : V)
  let body := modelRepeat false (gap + 1 + 1) (modelBlocks (n :: ns) (modelPush false tail))
  let left := modelPack word.reverse (1 : V)
  have ready := prepare .inc bound path gap n value ns suffix rank
  have issue := issue_increment bound left (modelPush false body)
  have action := increment_strobe gap n ns (modelPack (List.replicate i true) left) tail
  rw [List.replicate_succ' (n := i) (a := true), modelPack_append, modelPack_cons, modelPack_nil] at ready
  change Runs _ (modelConfig (issueControl .inc i) left
    (modelPack (List.replicate i true) (modelPush true (modelPush false body)))) at ready
  rw [← modelRepeat_nat] at action
  have back := carry_after_flags (canonical_safe_dispatch path) (i : V)
    (modelRepeat false (gap + 1 + 1 + 1 + 1) (modelBlocks (n :: ns) (modelPush true tail)))
  rw [← modelRepeat_add] at back
  have updated : modelPush true tail = modelBlocks ((value + 1) :: suffix) 0 := by
    simp only [tail, modelBlocks, modelRepeat_succ true (value + 1)]
  rw [updated, ← modelBlocks_append] at action back
  simpa only [modelFrame, add_assoc, add_left_comm, add_comm] using ready.trans ((issue.trans
      (by simpa only [← modelRepeat_nat, body, left] using action)).trans back)

private theorem enter_decrement {i : Nat} {word : List Bool} (bound : i < 9)
    (path : Path canonicalDecoder canonicalRank root word (issueControl .dec i))
    (gap n value : V) (ns suffix : List V) (rank : suffix.length = i) :
    Runs (modelFrame word (gap + (i : V) + 1 + 1 + 1 + 1) ((n :: ns) ++ value :: suffix))
      (modelConfig decrementEntry (modelRepeat true ((i + 1 : Nat) : V) (modelPack word.reverse 1))
        (modelPush false (modelRepeat false (gap + 1 + 1)
          (modelBlocks (n :: ns) (modelPush false (modelBlocks (value :: suffix) 0)))))) := by
  let body := modelPush false (modelRepeat false (gap + 1 + 1)
    (modelBlocks (n :: ns) (modelPush false (modelBlocks (value :: suffix) 0))))
  have ready := prepare .dec bound path gap n value ns suffix rank
  rw [List.replicate_succ' (n := i) (a := true), modelPack_append, modelPack_cons, modelPack_nil] at ready
  simpa only [body, modelRepeat_nat] using ready.trans (issue_decrement bound (modelPack word.reverse 1) body)

theorem decrement_model_positive {i : Nat} {word : List Bool} (bound : i < 9)
    (path : Path canonicalDecoder canonicalRank root word (issueControl .dec i))
    (gap n value : V) (ns suffix : List V) (rank : suffix.length = i) :
    Runs (modelFrame word (gap + (i : V) + 1 + 1 + 1 + 1) ((n :: ns) ++ (value + 1) :: suffix))
      (modelFrame (addressCarry word.reverse).reverse (gap + (i : V) + 1 + 1 + 1 + 1 + 1)
        ((n :: ns) ++ value :: suffix)) := by
  have enter := enter_decrement bound path gap n (value + 1) ns suffix rank
  have act := decrement_positive gap n value ns suffix
    (modelRepeat true ((i + 1 : Nat) : V) (modelPack word.reverse 1))
  have back := carry_after_flags (canonical_safe_dispatch path) ((i + 1 : Nat) : V)
    (modelRepeat false (gap + 1 + 1 + 1 + 1) (modelBlocks ((n :: ns) ++ value :: suffix) 0))
  rw [← modelRepeat_add] at back
  simpa only [modelFrame, Nat.cast_succ, add_assoc, add_left_comm, add_comm] using enter.trans (act.trans back)

theorem decrement_model_zero {i trailing : Nat} {word rest : List Bool} (bound : i < 9)
    (path : Path canonicalDecoder canonicalRank root word (issueControl .dec i))
    (split : word.reverse = List.replicate trailing true ++ false :: rest)
    (gap last : V) (before suffix : List V) (rank : suffix.length = i) :
    let bank := (before ++ [last]) ++ 0 :: suffix
    Runs (modelFrame word (gap + (i : V) + 1 + 1 + 1 + 1) bank)
      (modelFrame (addressCarry rest).reverse (gap + (i : V) + (trailing : V) + 1 + 1 + 1 + 1 + 1 + 1) bank) := by
  let bank := (before ++ [last]) ++ (0 : V) :: suffix
  have entry : Runs (modelFrame word (gap + (i : V) + 1 + 1 + 1 + 1) bank)
      (modelConfig decrementEntry (modelRepeat true ((i + 1 : Nat) : V) (modelPack word.reverse 1))
        (modelPush false (modelRepeat false (gap + 1 + 1)
          (modelBlocks (before ++ [last]) (modelPush false (modelBlocks (0 :: suffix) 0)))))) := by
    cases before with
    | nil => exact enter_decrement bound path gap last 0 [] suffix rank
    | cons n ns => exact enter_decrement bound path gap n 0 (ns ++ [last]) suffix rank
  have act := decrement_zero gap last before suffix
    (modelRepeat true ((i + 1 : Nat) : V) (modelPack word.reverse 1))
  have left : modelRepeat true ((i + 1 : Nat) : V) (modelPack word.reverse (1 : V)) =
      modelRepeat true ((trailing : V) + ((i + 1 : Nat) : V)) (modelPush false (modelPack rest 1)) := by
    rw [split, modelPack_append, modelPack_cons, ← modelRepeat_nat, modelRepeat_add]
  have safe := canonical_safe_dispatch path
  rw [split] at safe
  have back := skip_zero_and_carry safe.suffix.tail ((trailing : V) + ((i + 1 : Nat) : V))
    (modelRepeat false (gap + 1 + 1 + 1 + 1) (modelBlocks bank 0))
  have bankEq : before ++ last :: (0 : V) :: suffix = bank := by simp [bank, List.append_assoc]
  rw [left] at entry
  rw [left, bankEq] at act
  rw [← modelRepeat_add, ← modelRepeat_succ] at back
  simpa only [modelFrame, Nat.cast_succ, add_assoc, add_left_comm, add_comm] using entry.trans (act.trans back)

end PalomarI0469.ArithmeticMachine
