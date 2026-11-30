module
public import ZF186.Proof.Calibration
public import ZF186.Palomar.Representation
public import ZF186.Proof.SigmaSoundness
public import ZF192Support.Palomar.SigmaSoundness
public import ZF192Support.Independence.Theory.Consistency

@[expose] public section
namespace ZF186

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.SetTheory FFL.Entailment
open ZF192Support.OmegaInterpretation ZF192Support.Independence

/-- The compared claim, given a calibrated arithmetic theory. -/
theorem exact186Claim_of_calibration {T : ArithmeticTheory} [T.Δ₁]
    (hT : Calibration T literal186PhysicalSentence) : PalomarZF186.Exact186Claim := by
  have sigma : PalomarZF192Theory.ArithmeticSigma1Sound → ArithmeticSigma1SoundZF :=
    SigmaBridge.standalone_sound_implies_production
  refine ⟨haltSentence, haltSentence_represents, fun hc hp => ?_, fun hs => ⟨fun hp => ?_, fun hp => ?_⟩⟩
  · have := PalomarZF192Theory.consistent_iff_foundation.mp hc
    exact neg_unprovable_of_calibration hT
      ((PalomarZF192Theory.provable_neg_ofFoundationSentence_iff literal186PhysicalSentence).mp hp)
  · exact literal186_physical_unprovable (sigma hs)
      ((PalomarZF192Theory.provable_ofFoundationSentence_iff literal186PhysicalSentence).mp hp)
  · have := (sigma hs).consistent
    exact neg_unprovable_of_calibration hT
      ((PalomarZF192Theory.provable_neg_ofFoundationSentence_iff literal186PhysicalSentence).mp hp)


theorem calibration :
    Calibration (ZF192Support.Halting.theoryT ZF192Support.Halting.tmpl) literal186PhysicalSentence where
  base := ZF192Support.Halting.base
  consistent := fun hZF => by have := hZF; exact ZF192Support.Halting.consistent
  internal := ZF186.internal ZF192Support.Halting.tmpl ZF192Support.Halting.interpFacts ZF192Support.Halting.markAx_U
  absorb := fun _ h => ZF192Support.Halting.absorb h

end ZF186

namespace PalomarZF186

theorem exact186Claim : Exact186Claim := ZF186.exact186Claim_of_calibration ZF186.calibration

theorem nonhalting_of_consistent (h : PalomarZF192Theory.Consistent) :
    ¬ BinaryTape.Halts machine (BinaryTape.zc 0 [] []) := by
  letI := PalomarZF192Theory.consistent_iff_foundation.mp h
  exact ZF186.literal186_nonhalting_of_foundation_consistent

end PalomarZF186
