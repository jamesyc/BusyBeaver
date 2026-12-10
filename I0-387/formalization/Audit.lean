module
import Lean
import Solution

open Lean in
run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for name in [`I0_387.Standalone.i0Axiom, `I0_387.Standalone.haltingArithmetic,
      `I0_387.Standalone.exactClaim] do
    let .some _ := (← getEnv).find? name | throwError "Missing compared declaration {name}"
    let deps ← collectAxioms name
    for dep in deps do
      unless allowed.contains dep do throwError "{name} depends on {dep}"
    logInfo m!"{name} uses {deps}"
