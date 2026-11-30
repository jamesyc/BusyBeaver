module
public import I0469.ArithmeticDerivation
public import I0451.Logic.SearchMacros

@[expose] public section
namespace PalomarI0469.ArithmeticProofWords

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open I0451.Logic (Command ProofStore executeCommands executeCommands_append)
open I0451.Arithmetization (cantor cantorDecode cantor_decode_iff cantor_zero)
open ArithmeticDerivation (modelCodes modelTag)

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable abbrev axiomEncoding := NativeHilbert.template (modelCodes (V := V))

noncomputable def axioms (mode y formula : V) (s : ProofStore V) : ProofStore V :=
  let a := s.operand
  let b := s.cache + y
  ⟨if mode = a ∨ mode = b then 0 else axiomEncoding.bundle a b mode,
    (axiomEncoding.heads a b mode formula).foldr cantor
      (cantor (modelTag 2 a s.cache) (cantor s.top s.stack)), 0, 0⟩

/-- The native command algebra in an arithmetic model. Formula tags and
the two EXTRA values come from the same definitions as the proof books. -/
noncomputable def execute : Command V → ProofStore V → Option (ProofStore V)
  | .mp p, s =>
    let arg := s.operand + p
    if s.cache = modelTag 0 s.top arg then some ⟨arg, cantor 0 s.stack, arg, 0⟩
    else some ⟨0, s.stack, arg, 0⟩
  | .drop p, s => some ⟨s.cache, cantor s.top s.stack, s.operand + p, s.cache⟩
  | .nip p, s => if s.cache = 1 then none
    else some ⟨s.top, (cantorDecode s.stack).2, s.operand + p, (cantorDecode s.stack).1⟩
  | .extra _, s => some ⟨(ExtraOutput.rankCode : V), cantor (ExtraOutput.choiceCode : V) (cantor s.top s.stack), 0, 0⟩
  | .ax c p y f, s => some (axioms c y f {s with operand := s.operand + p})

def Effect (word : List (Command V)) (start finish : ProofStore V) : Prop :=
  let result := executeCommands execute word start
  result = none ∨ result = some finish

namespace Effect

theorem append {a b : List (Command V)} {s t u : ProofStore V} (first : Effect a s t) (last : Effect b t u) :
    Effect (a ++ b) s u := by
  unfold Effect at first last ⊢
  dsimp only at first last ⊢
  rw [executeCommands_append]
  rcases first with h | h
  · exact Or.inl (by simp only [h, Option.bind_none])
  · rw [h]
    exact last

theorem single {c : Command V} {first last : ProofStore V} (h : execute c first = some last) : Effect [c] first last :=
  Or.inr (by simp [executeCommands, h])

end Effect

def neutral (stack : V) : ProofStore V := ⟨0, stack, 0, 0⟩

def nips (count : Nat) : List (Command V) := List.replicate count (.nip 0)

theorem pop_head (top head tail operand cache : V) :
    Effect [.nip 0] ⟨top, cantor head tail, operand, cache⟩ ⟨top, tail, operand, head⟩ := by
  by_cases hit : cache = 1
  · exact Or.inl (by simp [executeCommands, execute, hit])
  · have unpack := (cantor_decode_iff (cantor head tail) head tail).mpr rfl
    exact Effect.single (by simp [execute, hit, unpack])

theorem pop_to (leading : List V) (top last tail operand cache : V) :
    Effect (nips (leading.length + 1)) ⟨top, (leading ++ [last]).foldr cantor tail, operand, cache⟩
      ⟨top, tail, operand, last⟩ := by
  induction leading generalizing cache with
  | nil => exact pop_head top last tail operand cache
  | cons h hs ih =>
    simpa [nips, List.replicate_succ, Nat.add_assoc] using
      (pop_head top h ((hs ++ [last]).foldr cantor tail) operand cache).append (ih h)

def saveTop (operand : V) : List (Command V) := [.ax operand 0 0 0] ++ nips 9 ++ [.mp 0]

theorem save_top (top stack operand cache : V) :
    Effect (saveTop operand) ⟨top, stack, operand, cache⟩ (neutral (cantor top stack)) := by
  let heads := axiomEncoding.heads operand cache operand 0
  let general := modelTag 2 operand cache
  let saved := cantor top stack
  have save : Effect [.ax operand 0 0 0] ⟨top, stack, operand, cache⟩
      ⟨0, (heads ++ [general]).foldr cantor saved, 0, 0⟩ := by
    apply Effect.single
    simp [execute, axioms, heads, general, saved, List.foldr_append]
  have pop := pop_to heads 0 general saved 0 0
  have length : heads.length + 1 = 9 := rfl
  rw [length] at pop
  have miss : general ≠ modelTag 0 (0 : V) 0 := by simp [general, modelTag]
  have reset : Effect [.mp 0] ⟨0, saved, 0, general⟩ (neutral saved) :=
    Effect.single (by simp [execute, miss, neutral])
  exact save.append (pop.append reset)

theorem extra (tail : V) : Effect [.extra 0] (neutral tail)
    ⟨(ExtraOutput.rankCode : V), cantor (ExtraOutput.choiceCode : V) (cantor 0 tail), 0, 0⟩ :=
  Effect.single rfl

/-- Clear an AX or EXTRA frame while retaining its top formula. -/
theorem keep_top (others : List V) (top tail cache : V) :
    Effect (nips (others.length + 1) ++ saveTop 0)
      ⟨top, (others ++ [0]).foldr cantor tail, 0, cache⟩ (neutral (cantor top tail)) :=
  (pop_to others top 0 tail 0 cache).append (save_top top tail 0 0)

def selectWord (before after : Nat) : List (Command V) :=
  nips (before + 1) ++ [.drop 0] ++ nips (after + 2) ++ saveTop 0

theorem select_formula (before after : List V) (selected top tail cache : V) :
    Effect (selectWord before.length after.length)
      ⟨top, (before ++ selected :: after ++ [0]).foldr cantor tail, 0, cache⟩
      (neutral (cantor selected tail)) := by
  let remaining := (after ++ [0]).foldr cantor tail
  have first := pop_to before top selected remaining 0 cache
  have stack : (before ++ [selected]).foldr cantor remaining =
      (before ++ selected :: after ++ [0]).foldr cantor tail := by simp [remaining, List.foldr_append]
  rw [stack] at first
  have choose : Effect [.drop 0] ⟨top, remaining, 0, selected⟩
      ⟨selected, cantor top remaining, 0, selected⟩ := Effect.single (by simp [execute])
  have discard := keep_top (top :: after) selected tail selected
  simpa only [selectWord, List.length_cons, Nat.succ_eq_add_one, Nat.add_assoc, List.cons_append,
    List.foldr_cons, remaining, List.append_assoc] using first.append (choose.append discard)

theorem save_rank (tail : V) : Effect ([.extra 0] ++ nips 2 ++ saveTop 0) (neutral tail)
    (neutral (cantor (ExtraOutput.rankCode : V) tail)) := by
  simpa only [List.append_assoc, List.length_cons, List.length_nil, Nat.zero_add] using
    (extra tail).append (keep_top [((ExtraOutput.choiceCode : Nat) : V)] (ExtraOutput.rankCode : V) tail 0)

theorem save_choice (tail : V) : Effect ([.extra 0] ++ selectWord 0 0) (neutral tail)
    (neutral (cantor (ExtraOutput.choiceCode : V) tail)) :=
  (extra tail).append (select_formula [] [] (ExtraOutput.choiceCode : V) (ExtraOutput.rankCode : V) tail 0)

theorem save_bundle {a b c : V} (left : c ≠ a) (right : c ≠ b) (tail : V) :
    Effect ([.ax c a b 0] ++ nips 10 ++ saveTop 0) (neutral tail)
      (neutral (cantor (axiomEncoding.bundle a b c) tail)) := by
  let top := axiomEncoding.bundle a b c
  let others := axiomEncoding.heads a b c 0 ++ [modelTag 2 a 0]
  have ax : Effect [.ax c a b 0] (neutral tail) ⟨top, (others ++ [0]).foldr cantor tail, 0, 0⟩ := by
    apply Effect.single
    simp [execute, axioms, neutral, top, others, List.foldr_append, left, right]
  have kept := keep_top others top tail 0
  have length : others.length + 1 = 10 := rfl
  rw [length] at kept
  simpa only [List.append_assoc] using ax.append kept

theorem save_head {a b c x f : V} (member : f ∈ axiomEncoding.heads a b c x) :
    ∃ word : List (Command V), ∀ tail, Effect word (neutral tail) (neutral (cantor f tail)) := by
  obtain ⟨before, after, split⟩ := List.mem_iff_append.mp member
  let rest := after ++ [modelTag 2 a 0]
  let top := if c = a ∨ c = b then 0 else axiomEncoding.bundle a b c
  refine ⟨[.ax c a b x] ++ selectWord before.length rest.length, fun tail => ?_⟩
  have ax : Effect [.ax c a b x] (neutral tail) ⟨top, (before ++ f :: rest ++ [0]).foldr cantor tail, 0, 0⟩ := by
    apply Effect.single
    simp [execute, axioms, neutral, List.foldr_append, split, rest, top]
  exact ax.append (select_formula before rest f top tail 0)

def generalizeWord (label : V) : List (Command V) := [.nip 0, .ax label label 0 0] ++ selectWord 8 0

theorem generalize (label form tail : V) : Effect (generalizeWord label) (neutral (cantor form tail))
    (neutral (cantor (modelTag 2 label form) tail)) := by
  let heads := axiomEncoding.heads label form label 0
  let general := modelTag 2 label form
  have read := pop_head 0 form tail 0 0
  have ax : Effect [.ax label label 0 0] ⟨0, tail, 0, form⟩
      ⟨0, (heads ++ [general, 0]).foldr cantor tail, 0, 0⟩ := by
    apply Effect.single
    simp [execute, axioms, List.foldr_append, heads, general]
  have selected := select_formula heads [] general 0 tail 0
  have length : heads.length = 8 := rfl
  rw [length] at selected
  exact read.append (ax.append selected)

def detachWord (b : V) : List (Command V) := [.nip 0, .drop 0, .nip 0, .nip 0, .mp b, .nip 0] ++ saveTop b

theorem detach (a b tail : V) : Effect (detachWord b) (neutral (cantor a (cantor (modelTag 0 a b) tail)))
    (neutral (cantor b tail)) := by
  let conditional := modelTag 0 a b
  have read := pop_head 0 a (cantor conditional tail) 0 0
  have load : Effect [.drop 0] ⟨0, cantor conditional tail, 0, a⟩
      ⟨a, cantor 0 (cantor conditional tail), 0, a⟩ := Effect.single (by simp [execute])
  have first := pop_head a 0 (cantor conditional tail) 0 a
  have second := pop_head a conditional tail 0 0
  have applyMp : Effect [.mp b] ⟨a, tail, 0, conditional⟩ ⟨b, cantor 0 tail, b, 0⟩ :=
    Effect.single (by simp [execute, conditional])
  have erase := pop_head b 0 tail b 0
  exact read.append (load.append (first.append (second.append (applyMp.append (erase.append (save_top b tail b 0))))))

end PalomarI0469.ArithmeticProofWords
