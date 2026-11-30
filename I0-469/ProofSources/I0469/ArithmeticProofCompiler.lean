module
public import I0469.ArithmeticRules
public import I0469.ArithmeticWordRuns

@[expose] public section
namespace PalomarI0469.ArithmeticProofWords

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open I0451.Arithmetization
open I0451.Logic (Command ProofStore executeCommands)
open ArithmeticDerivation (Derivable modelCodes modelTag)

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

def CodedEffect (word : V) (first last : ProofStore V) : Prop :=
  Runs word (storeCode first) 0 ∨ Runs word (storeCode first) (storeCode last)

theorem CodedEffect.append {a b full : V} {first mid last : ProofStore V}
    (before : CodedEffect a first mid) (after : CodedEffect b mid last)
    (joined : AppendedPrefix a b (lh b) full) : CodedEffect full first last := by
  rcases before with halted | moved
  · exact Or.inl (halted.append (Runs.zero b) joined)
  · rcases after with halted | finished
    · exact Or.inl (moved.append halted joined)
    · exact Or.inr (moved.append finished joined)

/-- A word either reaches the NIP halt or pushes exactly one formula,
preserving the existing proof stack. -/
def Compiles (f : V) : Prop :=
  ∃ word, Seq word ∧ ∀ tail, CodedEffect word (neutral tail) (neutral (cantor f tail))

theorem Compiles.template {f : V} (word : List (Command V))
    (runs : ∀ tail, Effect word (neutral tail) (neutral (cantor f tail))) : Compiles f :=
  ⟨encodeTemplate word, encodeTemplate_seq word, fun tail => (runs tail).coded⟩

theorem Compiles.generalize {f : V} (proof : Compiles f) (label : V) : Compiles (modelTag 2 label f) := by
  obtain ⟨word, seq, effect⟩ := proof
  obtain ⟨full, joined⟩ := appendedSequence_exists seq (encodeTemplate (generalizeWord label))
  exact ⟨full, joined.sequence, fun tail => (effect tail).append
    (ArithmeticProofWords.generalize label f tail).coded joined⟩

theorem Compiles.detach {a b : V} (premise : Compiles a) (implication : Compiles (modelTag 0 a b)) : Compiles b := by
  obtain ⟨left, _, first⟩ := premise
  obtain ⟨right, seq, second⟩ := implication
  obtain ⟨loaded, both⟩ := appendedSequence_exists seq left
  obtain ⟨full, joined⟩ := appendedSequence_exists both.sequence (encodeTemplate (detachWord b))
  refine ⟨full, joined.sequence, fun tail => ?_⟩
  have stored := (second tail).append (first (cantor (modelTag 0 a b) tail)) both
  exact stored.append (ArithmeticProofWords.detach a b tail).coded joined

private theorem neutral_code_defined : 𝚺ᴬ₁-Function₁[V] (fun tail => storeCode (neutral tail)) := by
  unfold storeCode neutral
  definability

theorem compiles_defined : 𝚺ᴬ_[3]-Predicate[V] (Compiles : V → Prop) := by
  let read (v : Fin 2 → V) (tail : V) := CodedEffect (v 0) (neutral tail) (neutral (cantor (v 1) tail))
  let encode (tail : V) := storeCode (neutral tail)
  let : 𝚺ᴬ₁-Function₁[V] encode := neutral_code_defined
  have execution := runs_definable (V := V)
  have single : 𝚺ᴬ₁.Definable (V := V) (fun v : Fin 3 → V => read (v ·.succ) (v 0)) := by
    have tailIn : 𝚺ᴬ₁.DefinableFunction (V := V) (fun v : Fin 3 → V => encode (v 0)) :=
      Bounding.HierarchySymbol.DefinableFunction₁.comp (by definability)
    have tailOut : 𝚺ᴬ₁.DefinableFunction (V := V) (fun v : Fin 3 → V => encode (cantor (v 2) (v 0))) :=
      Bounding.HierarchySymbol.DefinableFunction₁.comp (by definability)
    have word : 𝚺ᴬ₁.DefinableFunction (V := V) (fun v : Fin 3 → V => v 1) := by definability
    exact Bounding.HierarchySymbol.Definable.or
      (Bounding.HierarchySymbol.DefinableRel₃.comp execution word tailIn
        (Bounding.HierarchySymbol.DefinableFunction.const 0))
      (Bounding.HierarchySymbol.DefinableRel₃.comp execution word tailIn tailOut)
  have arbitraryTail : 𝚷ᴬ_[2].Definable (V := V) (fun v : Fin 2 → V => ∀ tail, read v tail) :=
    Bounding.HierarchySymbol.Definable.all (single.of_lt (by decide))
  have higher : 𝚺ᴬ_[3].Definable (V := V) (fun v : Fin 2 → V => ∀ tail, read v tail) :=
    arbitraryTail.of_lt (by decide)
  apply Bounding.HierarchySymbol.Definable.exs
  exact Bounding.HierarchySymbol.Definable.and (by definability) higher

private noncomputable def wordRules : NativeHilbert.Rules (modelCodes (V := V)) where
  Prov := Compiles
  implies := Compiles.detach
  generalize label {_} proof := Compiles.generalize proof label
  head member := by
    obtain ⟨word, moves⟩ := save_head member
    exact Compiles.template word moves
  bundle left right := Compiles.template _ (save_bundle left right)

theorem compiles_derivation [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] {f : V} (proof : Derivable f) : Compiles f :=
  proof.interpret wordRules compiles_defined
    (Compiles.template (saveTop 0) fun tail => save_top 0 tail 0 0)
    (Compiles.template _ save_choice) (Compiles.template _ save_rank)

private def opening : List (Command V) := .extra 0 :: saveTop 0

private noncomputable def initialTail (s : ProofStore V) : V :=
  cantor (ExtraOutput.rankCode : V) (cantor (ExtraOutput.choiceCode : V) (cantor s.top s.stack))

private theorem opening_effect (s : ProofStore V) : Effect opening s (neutral (initialTail s)) := by
  have beginRun : Effect [.extra 0] s
      ⟨(ExtraOutput.rankCode : V), cantor (ExtraOutput.choiceCode : V) (cantor s.top s.stack), 0, 0⟩ :=
    Effect.single rfl
  exact beginRun.append (save_top _ _ 0 0)

private def ending : List (Command V) := [.nip 0, .nip 0]

private theorem close (tail : V) : Runs (encodeTemplate ending) (storeCode (neutral (cantor 1 tail))) 0 := by
  have code := template_runs ending (some (neutral (cantor 1 tail)))
  have packed := (cantor_decode_iff (cantor (1 : V) tail) 1 tail).mpr rfl
  simpa [ending, neutral, executeCommands, execute, packed, resultCode] using code

/-- Each internal refutation yields one scheduled word that halts from
every incoming store. The leading EXTRA packet gives a fixed lower
bound for its candidate, independently of the refutation length. -/
theorem refutation_word [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] (proof : Derivable (1 : V)) :
    ∃ word, Seq word ∧ 0 < lh word ∧ znth word 0 = packModelCommand (.extra 0) 0 ∧
      ∀ s : ProofStore V, Runs word (storeCode s) 0 := by
  obtain ⟨body, _, compiled⟩ := compiles_derivation proof
  let start := encodeTemplate (opening (V := V))
  let stop := encodeTemplate (ending (V := V))
  obtain ⟨afterOpen, entered⟩ := appendedSequence_exists (encodeTemplate_seq (opening (V := V))) body
  change AppendedPrefix start body (lh body) afterOpen at entered
  obtain ⟨whole, exited⟩ := appendedSequence_exists entered.sequence stop
  have startPos : (0 : V) < lh start := by simp [start, opening, encodeTemplate_length]
  have wholePos : (0 : V) < lh afterOpen := by
    rw [entered.length]
    exact startPos.trans_le (le_add_of_nonneg_right (by simp))
  have fullPos : (0 : V) < lh whole := by
    rw [exited.length]
    exact wholePos.trans_le (le_add_of_nonneg_right (by simp))
  refine ⟨whole, exited.sequence, fullPos, ?_, fun s => ?_⟩
  · rw [exited.first 0 wholePos, entered.first 0 startPos]
    exact encodeTemplate_head _ _
  · have before := (opening_effect s).coded
    change CodedEffect start s (neutral (initialTail s)) at before
    rcases before.append (compiled (initialTail s)) entered with halted | continued
    · exact halted.append (Runs.zero stop) exited
    · exact continued.append (close (initialTail s)) exited

private theorem extra_candidate_bound (tail : V) : (4 : V) ≤ packModelCommand (.extra 0) tail := by
  have small : (2 : V) + 0 < 3 + cantor (0 : V) tail := by
    have ordered : (2 : V) < 3 := by
      simpa only [Nat.cast_ofNat] using (Nat.cast_lt (α := V)).mpr (show (2 : Nat) < 3 by decide)
    simpa only [add_zero] using ordered.trans_le (le_add_of_nonneg_right (by simp))
  have lower := cantor_diagonal_lt (2 : V) 0 3 (cantor 0 tail) small
  have degree : cantor (2 : V) 0 = 3 := by
    simpa only [show M6.Source.Cantor.pair 2 0 = 3 from rfl, Nat.cast_ofNat, Nat.cast_zero] using
      (cantor_cast (V := V) 2 0).symm
  rw [degree] at lower
  exact succ_le_iff_lt.mpr lower

/-- The coded contradiction word fits the literal candidate enumeration
starting at the post-calibration entry. -/
theorem refutation_candidate [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] (proof : Derivable (1 : V)) :
    ∃ word writer, Seq word ∧ Iteration (queueWriter word) ⟪0, 0⟫ writer (lh word) ∧
      (4 : V) ≤ encodedQueueAt word writer 0 - 1 ∧ ∀ s : ProofStore V, Runs word (storeCode s) 0 := by
  obtain ⟨word, sequence, nonempty, starts, effect⟩ := refutation_word proof
  obtain ⟨writer, written⟩ := queueWriter_exists word 0
  refine ⟨word, writer, sequence, written, ?_, effect⟩
  rw [encodedQueueAt_cons written nonempty, starts, packetWithTail_packModelCommand, add_tsub_cancel_right]
  exact extra_candidate_bound _

end PalomarI0469.ArithmeticProofWords
