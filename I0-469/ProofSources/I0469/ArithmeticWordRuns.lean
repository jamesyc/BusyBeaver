module
public import I0469.ArithmeticPackets
public import I0451.ArithmeticWordTemplates

@[expose] public section
namespace PalomarI0469.ArithmeticProofWords

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open I0451.Arithmetization
open I0451.Logic (Command ProofStore executeCommands executeCommands_append)

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable def wordStep (word state : V) : V :=
  ⟪π₁ state + 1, packetStep (znth word (π₁ state)) (π₂ state)⟫

theorem wordStep_defined : 𝚺ᴬ₁-Function₂[V] (wordStep : V → V → V) := by
  have read := packetStep_definable
    (fun v : Fin 2 → V => znth (v 0) (π₁ (v 1))) (fun v => π₂ (v 1)) (by definability) (by definability)
  unfold wordStep
  definability

theorem wordStep_fixed (word : V) : 𝚺ᴬ₁-Function₁[V] (wordStep word) := by
  have step := wordStep_defined (V := V)
  definability

def Runs (word start finish : V) : Prop :=
  ∃ history, Iteration (wordStep word) ⟪0, start⟫ history (lh word) ∧ π₂ (znth history (lh word)) = finish

theorem next_value {word start history i : V}
    (run : Iteration (wordStep word) ⟪0, start⟫ history (lh word)) (inside : i < lh word) :
    π₂ (znth history (i + 1)) = packetStep (znth word i) (π₂ (znth history i)) := by
  have clock := run.clock (pi₁_pair _ _) (fun state => by simp [wordStep])
  simp only [run.advances i inside, wordStep, pi₂_pair, clock i (le_of_lt inside)]

/-- Compare a run against an arbitrary contiguous subword, for an
internally finite number of positions. Prefix and suffix use the same proof. -/
private theorem compare_slice {whole part fullTrace partTrace start middle offset : V}
    (full : Iteration (wordStep whole) ⟪0, start⟫ fullTrace (lh whole))
    (localRun : Iteration (wordStep part) ⟪0, middle⟫ partTrace (lh part))
    (starts : π₂ (znth fullTrace offset) = middle)
    (bounded : offset + lh part ≤ lh whole)
    (packets : ∀ i < lh part, znth whole (offset + i) = znth part i) :
    ∀ i ≤ lh part, π₂ (znth fullTrace (offset + i)) = π₂ (znth partTrace i) := by
  intro i
  induction i using ISigma1.sigma1_succ_induction with
  | zero => intro _; rw [add_zero, starts, localRun.begins, pi₂_pair]
  | succ i ih =>
    intro fits
    have earlier := succ_le_iff_lt.mp fits
    have inside : offset + i < lh whole := (add_lt_add_right earlier offset).trans_le bounded
    rw [← add_assoc, next_value full inside, next_value localRun earlier, packets i earlier, ih (le_of_lt earlier)]
  | hP => definability

theorem Runs.append {left right whole start middle finish : V}
    (first : Runs left start middle) (last : Runs right middle finish)
    (joined : AppendedPrefix left right (lh right) whole) : Runs whole start finish := by
  obtain ⟨leftTrace, leftRun, boundary⟩ := first
  obtain ⟨rightTrace, rightRun, endpoint⟩ := last
  obtain ⟨history, fullRun⟩ := Iteration.exists (wordStep whole) (wordStep_fixed whole) ⟪0, start⟫ (lh whole)
  have atZero : π₂ (znth history 0) = start := by rw [fullRun.begins, pi₂_pair]
  have leftSize : (0 : V) + lh left ≤ lh whole := by rw [joined.length]; simp
  have leftPart := compare_slice fullRun leftRun atZero leftSize
    (fun i hi => by simpa only [zero_add] using joined.first i hi) (lh left) (le_refl _)
  have atJoin : π₂ (znth history (lh left)) = middle := by simpa only [zero_add, boundary] using leftPart
  have suffix := compare_slice fullRun rightRun atJoin (le_of_eq joined.length.symm) joined.last (lh right) (le_refl _)
  exact ⟨history, fullRun, joined.length.symm ▸ suffix.trans endpoint⟩

theorem Runs.zero (word : V) : Runs word 0 0 := by
  obtain ⟨history, execution⟩ := Iteration.exists (wordStep word) (wordStep_fixed word) ⟪0, 0⟫ (lh word)
  refine ⟨history, execution, ?_⟩
  have halt : ∀ i ≤ lh word, π₂ (znth history i) = 0 := by
    intro i
    induction i using ISigma1.sigma1_succ_induction with
    | zero => intro _; simp [execution.begins]
    | succ i ih =>
      intro bound
      have earlier := succ_le_iff_lt.mp bound
      rw [next_value execution earlier, ih (le_of_lt earlier)]
      exact packetStep_zero _
    | hP => definability
  exact halt _ (le_refl _)

theorem Runs.empty (store : V) : Runs ∅ store store := by
  have history := Iteration.singleton (wordStep ∅) ⟪0, store⟫
  refine ⟨_, by simpa only [lh_empty] using history, ?_⟩
  simp [history.begins]

theorem Runs.single (packet store : V) : Runs (∅ ⁀' packet) store (packetStep packet store) := by
  let word := (∅ : V) ⁀' packet
  have empty : Seq (∅ : V) := seq_empty
  have length : lh word = 1 := by simp [word, empty.lh_seqCons]
  have item : znth word 0 = packet := by simpa [word] using znth_append_last empty packet
  have beginRun := Iteration.singleton (wordStep word) ⟪0, store⟫
  change Runs word store (packetStep packet store)
  refine ⟨_, by simpa only [length, zero_add] using beginRun.append, ?_⟩
  rw [length, ← zero_add (1 : V), beginRun.append_value, beginRun.begins]
  simp [wordStep, item]

private theorem execute_packet (cmd : Command V) (s : Option (ProofStore V)) :
    packetStep (packModelCommand cmd 0) (resultCode s) = resultCode (s.bind (execute cmd)) := by
  cases s with
  | none => simp [resultCode]
  | some store => exact packetStep_pack cmd 0 store

theorem template_runs (word : List (Command V)) (s : Option (ProofStore V)) :
    Runs (encodeTemplate word) (resultCode s) (resultCode (s.bind (executeCommands execute word))) := by
  induction word using List.reverseRecOn with
  | nil =>
    have same : s.bind (executeCommands execute []) = s := by cases s <;> rfl
    rw [same, encodeTemplate_nil]
    exact Runs.empty _
  | append_singleton word cmd ih =>
    let middle := s.bind (executeCommands execute word)
    have single := Runs.single (packModelCommand cmd 0) (resultCode middle)
    rw [execute_packet] at single
    have joined := ih.append single (appended_single (encodeTemplate_seq word))
    have binds : middle.bind (execute cmd) = s.bind (executeCommands execute (word ++ [cmd])) := by
      unfold middle
      rw [Option.bind_assoc]
      congr 1
      funext store
      rw [executeCommands_append]
      congr 1
      funext t
      cases outcome : execute cmd t <;> simp [executeCommands, outcome]
    rw [encodeTemplate_snoc]
    simpa only [binds] using joined

theorem Effect.coded {word : List (Command V)} {first last : ProofStore V} (proof : Effect word first last) :
    Runs (encodeTemplate word) (storeCode first) 0 ∨
      Runs (encodeTemplate word) (storeCode first) (storeCode last) := by
  have ran := template_runs word (some first)
  rcases proof with halt | continuation
  · exact Or.inl (by simpa [halt, resultCode] using ran)
  · exact Or.inr (by simpa [continuation, resultCode] using ran)

theorem runs_definable : 𝚺ᴬ₁-Relation₃[V] (Runs : V → V → V → Prop) := by
  have update := wordStep_defined (V := V)
  have test : 𝚺ᴬ₁-Relation₃[V] (fun (word initial result : V) => ∃ history : V,
    Seq history ∧ lh history = lh word + 1 ∧ znth history 0 = ⟪0, initial⟫ ∧
    (∀ i < lh word, znth history (i + 1) = wordStep word (znth history i)) ∧
    π₂ (znth history (lh word)) = result) := by definability
  change 𝚺ᴬ₁.Definable (V := V) (fun v : Fin 3 → V => Runs (v 0) (v 1) (v 2))
  exact test.of_iff fun _ =>
    ⟨fun ⟨history, ran, result⟩ => ⟨history, ran.sequence, ran.size, ran.begins, ran.advances, result⟩,
      fun ⟨history, seq, size, begins, advances, result⟩ => ⟨history, ⟨seq, size, begins, advances⟩, result⟩⟩

end PalomarI0469.ArithmeticProofWords
