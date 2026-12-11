module
public import Turing.Theory.ZF.ArithmeticSentences
public import Turing.Arithmetic.PackedHalting
@[expose] public section

namespace Turing.Theory.ZF
open Turing.Logic.FirstOrder
open Turing.Machine.Packed
open Turing.ArithmeticMachine

/-- The generated set-theoretic halting sentence reads the packed clock in
every ZF model, using that model's own finite histories and natural numbers. -/
theorem packedHalting_reads_clock (machine : StandardMachine) :
    ReadsOnOmega (SetFormula.packedBlankHalting machine) (haltsDef machine).val := by
  refine ⟨SetFormula.packedHalting_closed machine 0,?_⟩
  intro V E inhabited model env D
  exact (SetFormula.eval_binaryHalting (stateEncoding machine 0) (symbolicTable machine 0)
    (startLabel machine 0) E env).trans (InternalClock.history_iff_arithmetic machine D)

theorem packedHalting_sigma1 (machine : StandardMachine) :
    ∃ p : SigmaFormula, p.bound 0 ∧
      (∀ (V : Type) (E : V → V → Prop) (inhabited : Nonempty V) (model : Model E)
        (s env : Nat → V), (∀ i, Internal.NatObject E (env i)) →
          (eval E (SetFormula.packedBlankHalting machine) s ↔ p.internalEval E env)) ∧
      ∀ env : Nat → Nat, p.natEval env ↔ HaltsFrom machine blank := by
  obtain ⟨p,scope,rep,meaning⟩ := (packedHalting_reads_clock machine).sigma_representation
    (haltsDef machine).sigma_prop
  exact ⟨p,scope,rep,fun env => (meaning env).trans (haltsDef_nat_for machine)⟩

end Turing.Theory.ZF
