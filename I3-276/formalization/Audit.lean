module
import Lean
import Solution
import I3_276.Machine.HaltGate

open Lean in
run_cmd do
  let env ← getEnv
  let standard : List Name := [`propext, `Classical.choice, `Quot.sound]
  let declarations := env.constants.fold (init := #[]) fun selected decl info =>
    if !info.isTheorem && !info.isAxiom then selected else
      match env.getModuleIdxFor? decl with
      | none => selected
      | some idx =>
        let mod := env.header.moduleNames[idx]!
        if mod == `Solution || Name.isPrefixOf `I3_276 mod then selected.push (decl, mod) else selected
  if declarations.isEmpty then throwError "No proof declarations found"
  let mut modules : NameSet := {}
  for (decl, mod) in declarations do
    for ax in (← collectAxioms decl) do
      unless standard.contains ax do
        throwError "{decl} ({mod}) depends on {ax}"
    modules := modules.insert mod
  logInfo m!"Verified axiom dependencies of {declarations.size} declarations across {modules.toList.length} I3_276 proof modules."

#check (I3_276.exactClaim : I3_276.IndependenceChallenge)
#print axioms I3_276.Theory.ZFAxiom
#print axioms I3_276.Theory.choiceAxiom
#print axioms I3_276.Theory.i3Axiom
#print axioms I3_276.Theory.Axiom
#print axioms I3_276.Theory.Consistent
#print axioms I3_276.Theory.ArithmeticSigma1Sound
#print axioms I3_276.exactClaim
#print axioms I3_276.haltingSentence_represents
#print axioms I3_276.nonhalting_iff_consistency
#print axioms I3_276.halting_unprovable
#print axioms I3_276.nonhalting_unprovable
#print axioms I3_276.codedCollapseAccepted
#print axioms I3_276.Search.literal_iff_source
#print axioms I3_276.literal_binding
#print axioms I3_276.blank_to_scheduler
#print axioms I3_276.VM.Decoder.graph_blank_halting_iff
#print axioms I3_276.VM.Decoder.checked
#print axioms I3_276.Search.scheduler_simulates
#print axioms I3_276.Search.concrete_layout
#print axioms I3_276.Lexical.lexical_placed
#print axioms I3_276.ModelSearch.main_exact
