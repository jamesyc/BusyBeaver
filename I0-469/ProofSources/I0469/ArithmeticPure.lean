module
public import I0469.ArithmeticIssue
public import I0469.PureStep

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

private theorem decode_left {word rev tail : List Bool} {port : Nat}
    (path : WindowRoute canonicalMachine ⟨root, [true], word⟩
      ⟨port, (rev ++ [true]).tail, (rev ++ [true]).headD false :: tail⟩)
    (stopped : commonPort port = true) (r : V) :
    Runs (modelConfig root 1 (modelPack word r))
      (modelFromLeft port (modelPack rev 1) (modelPack tail r)) := by
  obtain ⟨n, ran⟩ := (literal_window path stopped).run
  have tr := window_run ran (0 : V) r
  have marker : modelPack [true] (0 : V) = 1 := by simp [modelPush]
  have left : window ⟨port, (rev ++ [true]).tail, (rev ++ [true]).headD false :: tail⟩ (0 : V) r =
      modelFromLeft port (modelPack (rev ++ [true]) 0) (modelPack tail r) := by
    cases rev <;> simp only [window, List.nil_append, List.cons_append, List.tail_cons, List.headD_cons,
      modelPack_cons, modelPack_nil, List.foldr_cons, List.foldr_nil, modelFromLeft_push, modelPack]
  rw [left] at tr
  change I0451.Arithmetization.trace table (n : V)
    (modelConfig root (modelPack [true] 0) (modelPack word r)) =
    modelFromLeft port (modelPack (rev ++ [true]) 0) (modelPack tail r) at tr
  exact ⟨n, by simpa only [modelPack_append, marker] using tr⟩

private theorem split_mark {mark : Bool} {rev : List Bool} (present : mark ∈ rev) :
    ∃ n rest, rev = List.replicate n (!mark) ++ mark :: rest := by
  induction rev with
  | nil => contradiction
  | cons bit rest ih =>
    by_cases same : bit = mark
    · subst bit
      exact ⟨0, rest, rfl⟩
    · have other : bit = !mark := by cases bit <;> cases mark <;> simp_all
      have later : mark ∈ rest := by simpa only [List.mem_cons, Ne.symm same, false_or] using present
      obtain ⟨n, suffix, rfl⟩ := ih later
      exact ⟨n + 1, suffix, by rw [List.replicate_succ, List.cons_append, other]⟩

private theorem strip_ones {word rev rest : List Bool} {n count : Nat}
    (shape : word.reverse = true :: rev) (split : rev = List.replicate n (!true) ++ true :: rest) :
    stripMarked true word.reverse (count + 2) = stripMarked true rest count := by
  rw [shape]
  change stripMarked true rev (count + 1) = _
  rw [split, strip_first]

private theorem pad {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (n : Nat) (r : V) : modelRepeat false (n : V) (modelPush false r) =
      modelPack (List.replicate (n + 1) false) r := by
  rw [modelRepeat_nat, List.replicate_succ', modelPack_append, modelPack_cons, modelPack_nil]

/-- Execute a pure instruction on the literal machine. The gap and the
register tape lie in the model, so their values need no standard bound. -/
theorem pure_step_model {word : List Bool} {port : Nat}
    (path : Path canonicalDecoder canonicalRank root word port) (pure : purePort port = true) (r : V) :
    ∃ address growth, pureUpdate port word = some (address, growth) ∧
      Runs (modelConfig root 1 (modelPack word r))
        (modelConfig root 1 (modelPack (address ++ List.replicate growth false) r)) := by
  obtain ⟨rev, shape, enough, _⟩ := pure_decode_prefix path pure []
  have core := pure_window path pure (show word.reverse ++ [] = true :: rev by simpa using shape)
  have safe := canonical_safe_dispatch path
  rw [shape] at safe
  have safeRev : SafeDispatch 0 rev := safe.tail
  have length := congrArg List.length shape
  simp only [List.length_reverse, List.length_cons] at length
  have kind : port = breakOne ∨ port = continueZero ∨ port = continueOne ∨ port = canonicalContinueTwo := by
    simpa only [purePort, Bool.or_eq_true, beq_iff_eq] using pure
  rcases kind with rfl | rfl | rfl | rfl
  · have present : false ∈ rev := by simpa [requiredMarks] using enough false
    obtain ⟨n, rest, split⟩ := split_mark present
    have safeRest : SafeDispatch 0 rest := by rw [split] at safeRev; exact safeRev.suffix.tail
    have address := decode_left core (by decide +kernel) r
    rw [split] at address length
    simp only [Bool.not_false, modelPack_append, modelPack_cons, modelPack_nil, ← modelRepeat_nat] at address
    have restRun := skip_zero_and_carry safeRest (n : V) (modelPush false r)
    have growth : word.length - rest.length = n + 2 := by
      simp only [List.length_append, List.length_replicate, List.length_cons] at length
      omega
    have strip : stripMarked false word.reverse 1 = some rest := by
      rw [shape]
      change stripMarked false rev 1 = _
      rw [split, strip_first]
      cases rest <;> rfl
    refine ⟨(addressCarry rest).reverse, n + 2, by simp [pureUpdate, strip, growth], ?_⟩
    simpa only [pad, modelPack_append, List.replicate_succ (n := n + 1) (a := false), modelPack_cons] using
      address.trans restRun
  · have address := decode_left core (by decide +kernel) r
    have finish := address.trans (continue_to_root safeRev (modelPush false r))
    have growth : word.length - rev.length = 1 := by omega
    exact ⟨rev.reverse, 1, by simp [pureUpdate, breakOne, continueZero, continueOne,
      canonicalContinueTwo, continuations, shape, stripMarked, growth],
      by simpa only [modelPack_append, modelPack_cons, modelPack_nil, List.replicate_succ, List.replicate_zero] using finish⟩
  · have present : true ∈ rev := by simpa [requiredMarks, continuations, continueOne, canonicalContinueTwo] using enough true
    obtain ⟨n, rest, split⟩ := split_mark present
    have safeRest : SafeDispatch 0 rest := by rw [split] at safeRev; exact safeRev.suffix.tail
    have address := decode_left core (by decide +kernel) r
    rw [split] at address length
    simp only [Bool.not_true, modelPack_append, modelPack_cons, modelPack_nil, ← modelRepeat_nat] at address
    have restRun := skip_one_to_root safeRest (n : V) (modelPush false r)
    have growth : word.length - rest.length = n + 2 := by
      simp only [List.length_append, List.length_replicate, List.length_cons] at length
      omega
    have strip : stripMarked true word.reverse 2 = some rest := by
      simpa only [stripMarked] using strip_ones (count := 0) shape split
    refine ⟨rest.reverse, n + 2, by simp [pureUpdate, breakOne, continueOne, canonicalContinueTwo, continuations,
      strip, growth], ?_⟩
    simpa only [pad, modelPack_append, List.replicate_succ (n := n + 1) (a := false), modelPack_cons] using
      address.trans restRun
  · have count : 2 ≤ rev.count true := by simpa [requiredMarks, continuations] using enough true
    obtain ⟨n, middle, split⟩ := split_mark (List.count_pos_iff.mp (Nat.lt_of_lt_of_le (by decide) count))
    have more : 0 < middle.count true := by
      rw [split] at count
      have absent : (List.replicate n (!true)).count true = 0 := by simp [List.count_replicate]
      simp only [List.count_append, List.count_cons_self, absent] at count
      omega
    obtain ⟨m, rest, nextSplit⟩ := split_mark (List.count_pos_iff.mp more)
    have safeMiddle : SafeDispatch 0 middle := by rw [split] at safeRev; exact safeRev.suffix.tail
    have safeRest : SafeDispatch 0 rest := by rw [nextSplit] at safeMiddle; exact safeMiddle.suffix.tail
    rw [split, Bool.not_true] at core
    have suffix := continue_two_window n middle [false]
    simp only [List.append_assoc, List.cons_append] at core suffix
    have address := decode_left (port := continueOne) (rev := middle) (core.trans suffix) (by decide +kernel) r
    rw [nextSplit] at address
    simp only [Bool.not_true, modelPack_append, modelPack_cons, modelPack_nil] at address
    have restRun := skip_one_to_root safeRest (m : V) (modelPush false (modelPack (List.replicate n false) (modelPush false r)))
    have growth : word.length - rest.length = n + m + 3 := by
      simp only [split, nextSplit, List.length_append, List.length_replicate, List.length_cons] at length
      omega
    have strip : stripMarked true word.reverse 3 = some rest := by
      rw [strip_ones (count := 1) shape split]
      rw [nextSplit, strip_first]
      cases rest <;> rfl
    have zeros : false :: (List.replicate m false ++ false :: (List.replicate n false ++ [false])) =
        List.replicate (n + m + 3) false := by
      change List.replicate 1 false ++ (List.replicate m false ++ (List.replicate 1 false ++
        (List.replicate n false ++ List.replicate 1 false))) = _
      simp only [List.replicate_append_replicate]
      congr 1
      omega
    refine ⟨rest.reverse, n + m + 3, by simp [pureUpdate, breakOne, canonicalContinueTwo, continuations, strip, growth], ?_⟩
    have finish := address.trans (by simpa only [modelRepeat_nat] using restRun)
    simpa only [← zeros, modelPack_append, modelPack_cons, modelPack_nil] using finish

end PalomarI0469.ArithmeticMachine
