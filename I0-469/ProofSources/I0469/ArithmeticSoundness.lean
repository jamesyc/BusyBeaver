module
public import I0469.ArithmeticCalibrationModel
public import I0469.ArithmeticStoreInvariant

public section
namespace PalomarI0469.ArithmeticMachine

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open I0451.Arithmetization (trace trace_add trace_terminal trace_from_blank Terminal haltsDef_eval
  modelPush modelRepeat modelRepeat_succ modelPack modelPack_cons modelBlocks modelConfig modelSearchRegisters)
open I0451.Runtime (tapeRegistersWith)
open I0451.Logic (ProofStore)
open ArithmeticProofWords (Carried DerivableStack carried_decode_definable safe_command)
open ArithmeticDerivation (Derivable refutable_eval)
open ArithmeticHalting (table)

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private theorem finite_trace_bound (table : Nat) (last : V) :
    ∃ bound : V, ∀ t ≤ last, trace table t (0 : V) ≤ bound := by
  induction last using ISigma1.sigma1_succ_induction with
  | zero =>
    refine ⟨trace table (0 : V) 0, fun t ht => ?_⟩
    have eq : t = 0 := le_antisymm ht (by simp)
    rw [eq]
  | succ n ih =>
    obtain ⟨bound, known⟩ := ih
    refine ⟨max bound (trace table (n + 1) (0 : V)), fun t ht => ?_⟩
    rcases lt_or_eq_of_le ht with h | rfl
    · exact (known t (lt_succ_iff_le.mp h)).trans (le_max_left _ _)
    · exact le_max_right _ _
  | hP => definability

private theorem halted_trace_bound (halt : arithmeticHalting.val.Evalb (![] : Fin 0 → V)) :
    ∃ bound : V, ∀ t : V, trace table t (0 : V) ≤ bound := by
  obtain ⟨last, stopped⟩ := (haltsDef_eval table).mp halt
  have terminal : Terminal table (trace table last (0 : V)) := by
    rw [trace_from_blank]
    exact stopped
  obtain ⟨bound, known⟩ := finite_trace_bound table last
  refine ⟨bound, fun t => ?_⟩
  rcases le_total t last with before | after
  · exact known t before
  · obtain ⟨delay, rfl⟩ := exists_add_of_le after
    rw [trace_add, trace_terminal terminal]
    exact known last (le_refl _)

private theorem push_increases (b : Bool) (x : V) : x ≤ modelPush b x := by
  rw [modelPush, two_mul]
  exact (show x ≤ x + x by simp).trans (by simp)

private theorem repeat_retains_tail (b : Bool) (n tail : V) : tail ≤ modelRepeat b n tail := by
  induction n using ISigma1.sigma1_succ_induction with
  | zero => simp
  | succ n ih => rw [modelRepeat_succ]; exact ih.trans (push_increases _ _)
  | hP => definability

private theorem true_repeat_counts (n tail : V) : n ≤ modelRepeat true n tail := by
  induction n using ISigma1.sigma1_succ_induction with
  | zero => simp
  | succ n ih =>
    rw [modelRepeat_succ, modelPush, two_mul]
    simp only [Bool.toNat_true, Nat.cast_one]
    let cells := modelRepeat true n tail
    have extend : cells ≤ cells + cells := by simp
    simpa only [add_comm (1 : V)] using add_le_add_right (ih.trans extend) (1 : V)
  | hP => definability

private theorem pack_retains_tail (word : List Bool) (tail : V) : tail ≤ modelPack word tail := by
  induction word with
  | nil => exact le_refl _
  | cons x xs ih => rw [modelPack_cons]; exact ih.trans (push_increases _ _)

private theorem block_bounds {value : V} {bank : List V} (inside : value ∈ bank) :
    value ≤ modelBlocks bank 0 := by
  induction bank with
  | nil => exact (List.not_mem_nil inside).elim
  | cons first rest ih =>
    rcases List.mem_cons.mp inside with rfl | later
    · exact (le_of_lt (lt_add_one _)).trans (true_repeat_counts _ _)
    · exact (ih later).trans ((push_increases false _).trans (repeat_retains_tail true _ _))

private theorem frame_bounds {bank : List V} {x : V} (present : x ∈ bank)
    (word : List Bool) (gap : V) : x ≤ modelFrame word gap bank := by
  have bounds := (block_bounds present).trans ((repeat_retains_tail false gap _).trans
    (pack_retains_tail word _))
  let before := modelFrame word gap bank
  have last : π₂ (π₂ before) = modelPack word (modelRepeat false gap (modelBlocks bank 0)) := by
    simp [before, modelFrame, modelConfig]
  exact (last.symm ▸ bounds).trans ((pi₂_le_self (π₂ before)).trans (pi₂_le_self before))

/-- Internal halting implies a native proof of contradiction. If every
command is safe, it reaches arbitrarily large candidate counters, whereas
a terminal computation has a bounded, eventually constant trace. -/
theorem halt_implies_refutation (halt : arithmeticHalting.val.Evalb (![] : Fin 0 → V)) : Derivable (1 : V) := by
  classical
  by_contra safe
  obtain ⟨bound, bounded⟩ := halted_trace_bound halt
  let reserve := (initialBank.take 192).map fun n : Nat => (n : V)
  have nonempty : reserve ≠ [] := by
    simpa [reserve] using (show initialBank.take 192 ≠ [] by decide +kernel)
  have initial : Carried (⟨0, 0, 1, 0⟩ : ProofStore V) :=
    ⟨Derivable.single .truth, DerivableStack.empty, Derivable.single .truth⟩
  have start : BoundedCommandWith Carried reserve (4 : V) 0 :=
    BoundedCommandWith.of_reached first_command (le_refl _) initial
  let candidate := max 4 bound + 1
  have above : (4 : V) ≤ candidate := (le_max_left _ _).trans (le_of_lt (lt_add_one _))
  have progress : CommandProgress reserve Carried :=
    preserves_of_execute nonempty (fun cmd _ h => safe_command safe cmd h)
  have arrived := start.visits above progress carried_decode_definable
  obtain ⟨s, atCommand, _⟩ := arrived.fresh
  change ModelAt (0 : V) (Seed.site .fresh) (tapeRegistersWith reserve (modelSearchRegisters candidate 0 s)) at atCommand
  obtain ⟨gap, _, time, reached⟩ := atCommand
  have inBank : candidate ∈ tapeRegistersWith reserve (modelSearchRegisters candidate 0 s) := by
    apply List.mem_append_right
    apply List.mem_reverse.mpr
    exact List.mem_ofFn.mpr ⟨0, rfl⟩
  have found : candidate ≤ trace table time 0 := reached.symm ▸ frame_bounds inBank (Seed.site .fresh) gap
  exact (not_le_of_gt ((le_max_right (4 : V) bound).trans_lt (lt_add_one _))) (found.trans (bounded time))

theorem pa_halts_iff_native_refutable : 𝗣𝗔 ⊢ arithmeticHalting.val 🡘 ArithmeticDerivation.refutable.val := by
  apply Arithmetic.complete.{0} 𝗣𝗔 _
  intro M _ _
  have decoded : arithmeticHalting.val.Evalb (![] : Fin 0 → M) ↔ Derivable (1 : M) :=
    ⟨halt_implies_refutation, refutation_implies_halt⟩
  simpa only [models_iff, Semiformula.Realize, LogicalConnective.HomClass.map_iff, LogicalConnective.Prop.iff_eq,
    ← Semiformula.Evalb.eq_1] using decoded.trans (refutable_eval (V := M)).symm

end PalomarI0469.ArithmeticMachine
