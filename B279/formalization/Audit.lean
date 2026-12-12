module
import Lean.Util.CollectAxioms
import Solution

open Lean in
run_cmd do
  let env ← getEnv
  for mod in env.header.moduleNames do
    if Name.isPrefixOf `Cryptids mod || Name.isPrefixOf `TuringCryptids mod then
      throwError "Unexpected external provider module {mod}"
  let permitted : List Name := [`propext, `Classical.choice, `Quot.sound]
  let shared : List Name := [`Turing.Calculus.CGB2.BeforeAX,
    `Turing.SetTheory.Graphs, `Turing.SetTheory.GateModel.DirectZF,
    `Turing.Calculus.CGB2.Emitter, `Turing.Calculus.CGB2.Primitive, `Turing.Calculus.CGB2.Semantics,
    `Turing.RegisterMachine.LoopInvariant, `Turing.SetTheory.GateModel.OfZF,
    `Turing.RegisterMachine.ModelTree, `Turing.RegisterMachine.ModelReachability,
    `Turing.RegisterMachine.NumericEmbedding, `Turing.Machine.Packed.Reflection,
    `Turing.Machine.Tape.PackedHeader, `Turing.RegisterMachine.Tape.DecoderFrame,
    `Turing.RegisterMachine.Tape.DecoderFrameArithmetic, `Turing.RegisterMachine.Tree.NormalizeNop,
    `Turing.Calculus.CGB2.AxiomProgram, `Turing.Calculus.CGB2.Registers,
    `Turing.Logic.Membership.ExtensionModels, `Turing.Theory.ZF.Deduction,
    `Turing.Theory.ZF.OmegaCalibration, `Turing.Verification.VerifyInterval, `Turing.Arithmetic.Presentation.CraigPadding,
    `Turing.Arithmetic.Interpretation.Facts,
    `Turing.Arithmetic.Interpretation.SetModelFacts,
    `Turing.Arithmetic.DefinableClasses, `Turing.Arithmetic.InternalMoves,
    `Turing.SetTheory.Membership.ZF, `Turing.SetTheory.Classes.TruthSets,
    `Turing.Calculus.SevenHead.Internal, `Turing.SetTheory.Omega,
    `Turing.Arithmetic.NativePA, `Turing.Arithmetic.BetaTraces,
    `Turing.Calculus.CGB2.Named, `Turing.Calculus.CGB2.Certificates, `Turing.Calculus.CGB2.Proof,
    `Turing.RegisterMachine.ArithmeticBypass, `Turing.Arithmetic.RegisterDefinability,
    `Turing.Theory.ZF.Independence, `Turing.Theory.Berkeley ]
  let declarations := env.constants.fold (init := #[]) fun selected decl info =>
    if !info.isTheorem && !info.isAxiom then selected else
      match env.getModuleIdxFor? decl with
      | none => selected
      | some idx =>
        let mod := env.header.moduleNames[idx]!
        if mod == `Solution || Name.isPrefixOf `Berkeley_279 mod ||
            shared.any (·.isPrefixOf mod) then
          selected.push (decl, mod)
        else selected
  if declarations.isEmpty then throwError "No proof declarations found"
  let mut modules : NameSet := {}
  for (decl, mod) in declarations do
    for ax in (← collectAxioms decl) do
      unless permitted.contains ax do
        throwError "{decl} ({mod}) depends on nonpermitted axiom {ax}"
    modules := modules.insert mod
  logInfo m!"Verified axiom dependencies of {declarations.size} declarations across {modules.toList.length} project and shared proof modules."

#check Berkeley_279.IndependenceChallenge
#check Berkeley_279.MachineConsistencyGoal

example : Berkeley_279.IndependenceChallenge := Berkeley_279.exactClaim
example : Berkeley_279.MachineConsistencyGoal := Berkeley_279.nonhalting_iff_consistency

#print axioms Berkeley_279.exactClaim
#print axioms Berkeley_279.nonhalting_iff_consistency
#print axioms Berkeley_279.Published.machine_eq
#print axioms Berkeley_279.Published.berkeleyAxiom_eq
#print axioms Berkeley_279.Published.axiom_eq
#print axioms Berkeley_279.Published.haltingSentence_eq
#print axioms Berkeley_279.Published.representsArithmetic_iff
#print axioms Berkeley_279.Published.arithmeticSigma1Sound_iff
#print axioms Berkeley_279.Published.machineConsistencyGoal_iff
#print axioms Berkeley_279.Published.independenceChallenge_iff
#print axioms Berkeley_279.Published.nonhalting_iff_consistency
#print axioms Berkeley_279.Published.exactClaim
#print axioms Berkeley_279.ArithmeticCalibration.absorb
#print axioms Berkeley_279.ArithmeticCalibration.forces
#print axioms Turing.Calculus.CGB2.Named.Tait.named_closed
#print axioms Turing.Calculus.CGB2.Named.Tait.named_meaning
#print axioms Turing.Calculus.CGB2.Named.Tait.sentence_quote
#print axioms Turing.Calculus.CGB2.Named.Tait.compilation_sentence
#print axioms Berkeley_279.verifiedComputationalComponents
#print axioms Berkeley_279.Machine.literal_binding
#print axioms Berkeley_279.Machine.quotient_step
#print axioms Berkeley_279.Machine.quotient_run
#print axioms Berkeley_279.Machine.quotient_halting_iff
#print axioms Berkeley_279.Machine.blank_to_boot
#print axioms Berkeley_279.Native.Decoder.graph_blank_halting_iff
#print axioms Berkeley_279.Native.Decoder.normalized_program_eq
#print axioms Berkeley_279.Search.Emitter.prefix_runs
#print axioms Berkeley_279.Search.logicalHalts_iff_enumerator
#print axioms Berkeley_279.Search.blank_halting_iff_inconsistent
#print axioms Berkeley_279.Search.blank_nonhalting_iff_consistent
#print axioms Berkeley_279.Source.symbolic_output
#print axioms Berkeley_279.Source.emitter_output
#print axioms Berkeley_279.Source.emitter_is_prepend
#print axioms Berkeley_279.Source.first_noncollision
#print axioms Berkeley_279.Source.literal_search_iff_inconsistent
#print axioms Turing.Calculus.CGB2.BeforeAX.compiles_of_derives
#print axioms Turing.Calculus.CGB2.BeforeAX.enumeratorHalts_iff_inconsistent
#print axioms Berkeley_279.SetTheory.eval_axiom4_iff_displayed
#print axioms Berkeley_279.SetTheory.emitted_axiom4_has_multimap
#print axioms Turing.SetTheory.Graph.SelfCode.graphSentence_iff_selfGraphMovement
#print axioms Turing.SetTheory.Graph.SelfCode.graphSentence_has_setMultimap
#print axioms Berkeley_279.SetTheory.BerkeleySelfCode.emitted_axiom4_iff_selfGraphMovement
#print axioms Turing.GateModel.Direct.models_ZF
#print axioms Turing.GateModel.Direct.exists_separation
#print axioms Turing.GateModel.Direct.exists_replacement
#print axioms Turing.Calculus.CGB2.Semantics.decode_code
#print axioms Turing.Calculus.CGB2.Semantics.holds_code
#print axioms Berkeley_279.Interpretation.derivation_sound
#print axioms Berkeley_279.Interpretation.consistent_of_model
#print axioms Berkeley_279.Interpretation.model_is_ZF
#print axioms Turing.Calculus.CGB2.Semantics.gateHull_of_gateValid
#print axioms Berkeley_279.Interpretation.canonical_model_is_ZF_with_graph
#print axioms Turing.Calculus.CGB2.Semantics.gateHull_iff_gateValid
#print axioms Turing.Calculus.CGB2.Semantics.gateValid_of_ZF
#print axioms Berkeley_279.Interpretation.model_iff_ZF_with_graph
#print axioms Berkeley_279.Interpretation.consistent_of_ZF_with_graph
#print axioms Berkeley_279.machine_nonhalting_of_model
#print axioms Berkeley_279.machine_nonhalting_of_ZF_with_graph
#print axioms Berkeley_279.haltingSentence_represents
#print axioms Berkeley_279.standard_halting_iff
#print axioms Berkeley_279.Theory.berkeleyAxiom_closed
#print axioms Berkeley_279.Theory.consistent_of_arithmetic_soundness
