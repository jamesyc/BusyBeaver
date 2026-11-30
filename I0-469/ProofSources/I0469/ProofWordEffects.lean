module
public import I0469.ProofSearch
public import I0451.Logic.SearchMacros

@[expose] public section
namespace PalomarI0469.ProofWords
open NativeFormula (imp all)
open AXOutput (encoding)
open ProofSearch (executeWith axioms)
open M6.Source.Cantor
open I0451.Logic (Command ProofStore executeCommands executeCommands_append pushList pushList_cons pushList_append
  neutral nips saveTop)

def Effect (choice rank : Nat) (word : List Command) (start finish : ProofStore) : Prop :=
  let output := executeCommands (executeWith choice rank) word start
  output = none ∨ output = some finish

variable {choice rank : Nat}

local notation "WordEffect" => Effect choice rank

theorem Effect.then {a b : List Command} {s t u : ProofStore} (first : WordEffect a s t) (rest : WordEffect b t u) :
    WordEffect (a ++ b) s u := by
  unfold Effect at first rest ⊢
  dsimp only at first rest ⊢
  rw [executeCommands_append]
  rcases first with halted | advanced
  · exact Or.inl (by simp only [halted, Option.bind_none])
  · rw [advanced]
    exact rest

theorem Effect.single {c : Command} {s t : ProofStore} (h : executeWith choice rank c s = some t) : WordEffect [c] s t :=
  Or.inr (by simp [executeCommands, h])

private theorem extra_output (p : Nat) (s : ProofStore) :
    executeWith choice rank (.extra p) s = some ⟨rank, pair choice (pair s.top s.stack), 0, 0⟩ := rfl

theorem pop_head (top head tail operand cache : Nat) :
    WordEffect [.nip 0] ⟨top, pair head tail, operand, cache⟩ ⟨top, tail, operand, head⟩ := by
  by_cases hit : cache = 1
  · exact Or.inl (by simp [executeCommands, executeWith, hit])
  · exact Effect.single (by simp [executeWith, hit, decode_pair])

theorem pop_to (leading : List Nat) (top last tail operand cache : Nat) :
    WordEffect (nips (leading.length + 1)) ⟨top, pushList (leading ++ [last]) tail, operand, cache⟩
      ⟨top, tail, operand, last⟩ := by
  induction leading generalizing cache with
  | nil => exact pop_head top last tail operand cache
  | cons h hs ih =>
    simpa [nips, List.replicate_succ, Nat.add_assoc] using
      (pop_head top h (pushList (hs ++ [last]) tail) operand cache).then (ih h)

theorem save_top (top stack operand cache : Nat) :
    WordEffect (saveTop operand) ⟨top, stack, operand, cache⟩ (neutral (pair top stack)) := by
  let heads := encoding.heads operand cache operand 0
  let general := all operand cache
  have save : WordEffect [.ax operand 0 0 0] ⟨top, stack, operand, cache⟩
      ⟨0, pushList (heads ++ [general]) (pair top stack), 0, 0⟩ := by
    apply Effect.single
    simp [executeWith, axioms, heads, general, pushList_append, pushList]
  have pop : WordEffect (nips 9) ⟨0, pushList (heads ++ [general]) (pair top stack), 0, 0⟩
      ⟨0, pair top stack, 0, general⟩ := pop_to heads 0 general (pair top stack) 0 0
  have noMatch : general ≠ imp 0 0 := by
    change 4 * pair cache operand + 2 ≠ 0
    omega
  have reset : WordEffect [.mp 0] ⟨0, pair top stack, 0, general⟩ (neutral (pair top stack)) :=
    Effect.single (by simp [executeWith, noMatch, neutral])
  exact save.then (pop.then reset)

/-- A compiled proof word pushes its conclusion and a known finite
prefix without modifying the stack beneath it. -/
def Pushes (choice rank : Nat) (formula : Nat) : Prop :=
  ∃ word extras, ∀ tail, Effect choice rank word (neutral tail) (neutral (pushList (formula :: extras) tail))

theorem pushes_truth : Pushes choice rank 0 := ⟨saveTop 0, [], fun tail => save_top 0 tail 0 0⟩

theorem pushes_choice : Pushes choice rank choice := by
  let c := choice
  let j := rank
  refine ⟨[.extra 0, .nip 0, .drop 0] ++ saveTop 0, [j, 0], fun tail => ?_⟩
  have extra := Effect.single (extra_output (choice := choice) (rank := rank) 0 (neutral tail))
  have drop : WordEffect [.drop 0] ⟨j, pair 0 tail, 0, c⟩ ⟨c, pair j (pair 0 tail), 0, c⟩ := Effect.single rfl
  exact extra.then ((pop_head j c (pair 0 tail) 0 0).then (drop.then (save_top _ _ _ _)))

theorem pushes_rank : Pushes choice rank rank := by
  refine ⟨[.extra 0] ++ saveTop 0, [choice, 0], fun tail => ?_⟩
  have extra := Effect.single (extra_output (choice := choice) (rank := rank) 0 (neutral tail))
  exact extra.then (save_top _ _ _ _)

theorem pushes_bundle {a b c : Nat} (freshA : c ≠ a) (freshB : c ≠ b) : Pushes choice rank (encoding.bundle a b c) := by
  let rest := encoding.heads a b c 0 ++ [all a 0, 0]
  refine ⟨[.ax c a b 0] ++ saveTop 0, rest, fun tail => ?_⟩
  have ran : executeWith choice rank (.ax c a b 0) (neutral tail) =
      some ⟨encoding.bundle a b c, pushList rest tail, 0, 0⟩ := by
    simp [executeWith, axioms, neutral, freshA, freshB, rest, pushList_append, pushList]
  exact (Effect.single ran).then (save_top _ _ _ _)

theorem pushes_head (a b c x formula : Nat) (member : formula ∈ encoding.heads a b c x) : Pushes choice rank formula := by
  obtain ⟨before, after, divided⟩ := List.mem_iff_append.mp member
  let gate := if c = a ∨ c = b then 0 else encoding.bundle a b c
  let extras := gate :: (after ++ [all a 0, 0])
  refine ⟨[.ax c a b x] ++ nips (before.length + 1) ++ [.drop 0] ++ saveTop 0, extras, fun tail => ?_⟩
  let saved := pushList (after ++ [all a 0, 0]) tail
  have first : WordEffect [.ax c a b x] (neutral tail) ⟨gate, pushList (before ++ [formula]) saved, 0, 0⟩ := by
    apply Effect.single
    simp [executeWith, axioms, neutral, divided, gate, saved, pushList_append, pushList]
  have pop := pop_to (choice := choice) (rank := rank) before gate formula saved 0 0
  have drop : WordEffect [.drop 0] ⟨gate, saved, 0, formula⟩ ⟨formula, pair gate saved, 0, formula⟩ := Effect.single rfl
  simpa only [List.append_assoc, extras, pushList_cons, saved] using
    first.then (pop.then (drop.then (save_top _ _ _ _)))

/-- AX saves the generalization of the cached formula before producing
the logical heads, so a word can retrieve it with a fixed pop count. -/
theorem pushes_all {formula : Nat} (given : Pushes choice rank formula) (label : Nat) : Pushes choice rank (all label formula) := by
  obtain ⟨word, extras, compiled⟩ := given
  let general := all label formula
  let heads := encoding.heads label formula label 0
  refine ⟨word ++ [.nip 0, .ax label label 0 0] ++ nips 9 ++ [.drop 0] ++ saveTop 0,
    0 :: 0 :: extras, fun tail => ?_⟩
  let rest := pushList extras tail
  have cache := pop_head (choice := choice) (rank := rank) 0 formula rest 0 0
  have save : WordEffect [.ax label label 0 0] ⟨0, rest, 0, formula⟩
      ⟨0, pushList (heads ++ [general]) (pair 0 rest), 0, 0⟩ := by
    apply Effect.single
    simp [executeWith, axioms, general, heads, pushList_append, pushList]
  have pop : WordEffect (nips 9) ⟨0, pushList (heads ++ [general]) (pair 0 rest), 0, 0⟩
      ⟨0, pair 0 rest, 0, general⟩ := pop_to heads 0 general (pair 0 rest) 0 0
  have drop : WordEffect [.drop 0] ⟨0, pair 0 rest, 0, general⟩ ⟨general, pair 0 (pair 0 rest), 0, general⟩ :=
    Effect.single rfl
  simpa only [List.append_assoc, List.cons_append, List.nil_append, pushList_cons, rest, general] using
    (compiled tail).then (cache.then (save.then (pop.then (drop.then (save_top _ _ _ _)))))

theorem pushes_mp {premise conclusion : Nat} (antecedent : Pushes choice rank premise)
    (implication : Pushes choice rank (imp premise conclusion)) : Pushes choice rank conclusion := by
  obtain ⟨anteWord, anteExtra, anteProof⟩ := antecedent
  obtain ⟨impWord, impExtra, impProof⟩ := implication
  refine ⟨impWord ++ anteWord ++ [.nip 0, .drop 0] ++
    nips ((0 :: anteExtra).length + 1) ++ [.mp conclusion] ++ saveTop conclusion,
    0 :: impExtra, fun tail => ?_⟩
  let savedImp := pushList (imp premise conclusion :: impExtra) tail
  let savedRest := pushList anteExtra savedImp
  have start := (impProof tail).then (anteProof savedImp)
  have getAnte := pop_head (choice := choice) (rank := rank) 0 premise savedRest 0 0
  have expose : WordEffect [.drop 0] ⟨0, savedRest, 0, premise⟩
      ⟨premise, pair 0 savedRest, 0, premise⟩ := Effect.single rfl
  have getImp := pop_to (choice := choice) (rank := rank) (0 :: anteExtra) premise (imp premise conclusion) (pushList impExtra tail) 0 premise
  have mp : WordEffect [.mp conclusion] ⟨premise, pushList impExtra tail, 0, imp premise conclusion⟩
      ⟨conclusion, pair 0 (pushList impExtra tail), conclusion, 0⟩ :=
    Effect.single (by simp [executeWith])
  have readImp : WordEffect (nips ((0 :: anteExtra).length + 1))
      ⟨premise, pair 0 savedRest, 0, premise⟩ ⟨premise, pushList impExtra tail, 0, imp premise conclusion⟩ := by
    simpa [savedRest, savedImp, pushList_append] using getImp
  simpa only [List.append_assoc, List.cons_append, List.nil_append, pushList_cons] using
    start.then (getAnte.then (expose.then (readImp.then (mp.then (save_top _ _ _ _)))))

theorem word_halts_of_pushes (refutation : Pushes choice rank 1) :
    ∃ rest, ∀ p store, executeCommands (executeWith choice rank) (.extra p :: rest) store = none := by
  obtain ⟨word, extras, runs⟩ := refutation
  refine ⟨[.ax 0 0 0 0] ++ word ++ [.nip 0, .nip 0], fun p store => ?_⟩
  let ready := axioms 0 0 0 ⟨rank, pair choice (pair store.top store.stack), 0, 0⟩
  have clean : ready = neutral ready.stack := by simp [ready, axioms, neutral]
  have effect := runs ready.stack
  unfold Effect at effect
  change executeCommands (executeWith choice rank) (word ++ [.nip 0, .nip 0]) ready = none
  rw [clean, executeCommands_append]
  rcases effect with halt | advances
  · simp only [halt, Option.bind_none]
  · rw [advances]
    simp [executeCommands, executeWith, neutral, decode_pair]

end PalomarI0469.ProofWords
