module
public import I0469.ArithmeticCandidates
public import I0469.ArithmeticProofCompiler

@[expose] public section
namespace PalomarI0469.ArithmeticMachine

open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open I0451.Arithmetization (Iteration queueWriter encodedQueueAt encodedQueueAt_definable encodedQueueAt_cons
  packModelCommand packModelCommand_surjective packetWithTail packetWithTail_packModelCommand arithmeticCompare_defined)
open I0451.Logic (ProofStore)
open ArithmeticProofWords (Runs storeCode storeDecode storeDecode_code storeCode_nonzero packetStep_pack resultCode execute)

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private theorem contradiction_on_candidate {reserve : List V} {word writer : V} {s : ProofStore V}
    (written : Iteration (queueWriter word) ⟪0, 0⟫ writer (lh word))
    (fresh : AtCommand reserve (encodedQueueAt word writer 0 - 1) 0 s)
    (nonempty : reserve ≠ []) (ran : Runs word (storeCode s) 0)
    (never : ¬ arithmeticHalting.val.Evalb (![] : Fin 0 → V)) : False := by
  obtain ⟨history, execution, ended⟩ := ran
  let candidate := encodedQueueAt word writer 0 - 1
  let index (j : V) := if j = 0 then candidate else candidate + 1
  let queue (j : V) := if j = 0 then 0 else encodedQueueAt word writer j
  let code (j : V) := π₂ (znth history j)
  have payload (j : V) (inside : j < lh word) : commandPacket (index j) (queue j) =
      packetWithTail (znth word j) (encodedQueueAt word writer (j + 1)) := by
    have unpacked := encodedQueueAt_cons written inside
    by_cases zero : j = 0
    · subst j
      simp [index, queue, commandPacket, candidate, unpacked, add_tsub_cancel_right]
    · have live : encodedQueueAt word writer j ≠ 0 := by rw [unpacked]; simp
      simp [index, queue, commandPacket, zero, live, unpacked, add_tsub_cancel_right]
  have next (j : V) (inside : j < lh word) : followingCandidate (index j) (queue j) = index (j + 1) := by
    have live : encodedQueueAt word writer j ≠ 0 := by rw [encodedQueueAt_cons written inside]; simp
    by_cases zero : j = 0 <;> simp [followingCandidate, index, queue, zero, live]
  have sync : ∀ j ≤ lh word, AtCommand reserve (index j) (queue j) (storeDecode (code j)) ∧
      storeCode (storeDecode (code j)) = code j := by
    intro j
    induction j using ISigma1.sigma1_succ_induction with
    | zero =>
      intro _
      simp only [index, queue, code, if_pos rfl, execution.begins, pi₂_pair, storeDecode_code]
      exact ⟨fresh, trivial⟩
    | succ j ih =>
      intro fits
      have earlier := succ_le_iff_lt.mp fits
      obtain ⟨atPacket, canonical⟩ := ih (le_of_lt earlier)
      obtain ⟨cmd, oldTail, unpacked⟩ := packModelCommand_surjective (znth word j)
      let tail := encodedQueueAt word writer (j + 1)
      have exactPacket : packModelCommand cmd tail = commandPacket (index j) (queue j) := by
        rw [payload j earlier, ← unpacked, packetWithTail_packModelCommand]
      have run := atPacket.run_packet nonempty cmd exactPacket
      cases effect : execute cmd (storeDecode (code j)) with
      | none => exact (never (by simpa only [effect, outcome] using run)).elim
      | some after =>
        have result : code (j + 1) = storeCode after := by
          change π₂ (znth history (j + 1)) = storeCode after
          rw [ArithmeticProofWords.next_value execution earlier, ← unpacked]
          change ArithmeticProofWords.packetStep (packModelCommand cmd oldTail) (code j) = storeCode after
          rw [← canonical, packetStep_pack, effect]
          rfl
        have boundary : AtCommand reserve (index (j + 1)) (queue (j + 1)) after := by
          simpa only [effect, outcome, next j earlier, queue, if_neg (show j + 1 ≠ 0 by simp), tail] using run
        rw [result, storeDecode_code]
        exact ⟨boundary, rfl⟩
    | hP =>
      have turn : 𝚺ᴬ₁-Function₁[V] index := arithmeticCompare_defined (fun v : Fin 1 → V => v 0)
        (fun _ => 0) (fun _ => candidate) (fun _ => candidate + 1)
        (by definability) (by definability) (by definability) (by definability)
      have pending : 𝚺ᴬ₁-Function₁[V] queue := arithmeticCompare_defined (fun v : Fin 1 → V => v 0)
        (fun _ => 0) (fun _ => 0) (fun v => encodedQueueAt word writer (v 0))
        (by definability) (by definability) (by definability) (encodedQueueAt_definable word writer)
      have state : 𝚺ᴬ₁-Function₁[V] code := by unfold code; definability
      have recode : 𝚺ᴬ₁-Function₁[V] (fun j => storeCode (storeDecode (code j))) := by
        unfold storeCode storeDecode
        definability
      have boundary := Bounding.HierarchySymbol.DefinableRel₃.comp
        (command_definable reserve) turn pending state
      have canonical : 𝚺ᴬ₁.Definable (V := V)
          (fun v : Fin 1 → V => storeCode (storeDecode (code (v 0))) = code (v 0)) := by
        have equal : 𝚺ᴬ₁.Definable (V := V) (fun v : Fin 2 → V => v 0 = v 1) :=
          Bounding.HierarchySymbol.Definable.equal' 0 1
        let fields : Fin 2 → (Fin 1 → V) → V :=
          ![fun v => storeCode (storeDecode (code (v 0))), fun v => code (v 0)]
        exact equal.substitution (f := fields) (by
          intro i
          cases i using Fin.cases with
          | zero => exact recode
          | succ i => exact Fin.cases state (fun j => j.elim0) i)
      have guard : 𝚷ᴬ_[1].Definable (V := V) (fun v : Fin 1 → V => v 0 ≤ lh word) := by
        definability
      exact Bounding.HierarchySymbol.Definable.imp guard (boundary.and canonical)
  obtain ⟨_, canonical⟩ := sync (lh word) (le_refl _)
  exact storeCode_nonzero _ (canonical.trans ended)

theorem refutation_implies_halt [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] (proof : ArithmeticDerivation.Derivable (1 : V)) :
    arithmeticHalting.val.Evalb (![] : Fin 0 → V) := by
  classical
  by_contra never
  obtain ⟨word, writer, _, written, later, halts⟩ := ArithmeticProofWords.refutation_candidate proof
  let reserve := (initialBank.take 192).map fun n : Nat => (n : V)
  have present : reserve ≠ [] := by
    simpa [reserve] using (show initialBank.take 192 ≠ [] by decide +kernel)
  have start : BoundedCommand reserve (4 : V) 0 := first_command.bounded (le_refl _)
  obtain ⟨s, fresh⟩ := (start.visits later present never).fresh
  exact contradiction_on_candidate written fresh present (halts s) never

/-- PA verifies the exact direction needed for the nonhalting argument
even when the given native proof book is internally nonstandard. -/
theorem pa_nonhalting_implies_native_consistency :
    𝗣𝗔 ⊢ (∼arithmeticHalting.val) 🡒 ∼ArithmeticDerivation.refutable.val := by
  apply Arithmetic.complete.{0} 𝗣𝗔 _
  intro M _ _
  have sound : ¬ arithmeticHalting.val.Evalb (![] : Fin 0 → M) →
      ¬ ArithmeticDerivation.refutable.val.Evalb (![] : Fin 0 → M) :=
    fun never refutes => never (refutation_implies_halt (ArithmeticDerivation.refutable_eval.mp refutes))
  simpa only [models_iff, Semiformula.Realize, LogicalConnective.HomClass.map_imply,
    LogicalConnective.HomClass.map_neg, LogicalConnective.Prop.arrow_eq, LogicalConnective.Prop.neg_eq] using sound

end PalomarI0469.ArithmeticMachine
